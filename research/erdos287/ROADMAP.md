# A guide to the proofs and the open cases

**G41b is paused.** [See the current alternatives and missing estimates](g41/G41b.md). [The original verification](original/replay/README.md) stands separately.

> **1 January 2027 update.** The [original G41 Lean development](original/README.md) includes the subsequent proofs of the upper estimates and the lower interval certificates. The [joint check](original/replay/README.md) passed all 33 targets. The diagram below records the earlier stage of 31 December.

[Overview](README.md) · [Verification record](PROGRESS.md) · [Reproduction](reproduction/README.md) · [Credits](CREDITS.md)

Start with one increasing list of denominators $1<A=s_1<\cdots<s_k=M$ whose reciprocals sum to 1. If all jumps have size 1 or 2, then for each $A\le j<M$ the list contains $j$ or $j+1$. Finding two consecutive omissions inside the interval rules the list out.

## The current proof and what is missing

```text
Does every exact list have a jump of at least three?
                          │
        Find two compulsory omissions z, z+1
                          │
        Are they inside the span of the list?
                ┌─────────┴─────────┐
         Bound the start       Move the pair
         using the last row    beyond M/e
                │                   │
         G38 and G39             G41
         special maxima          every M ≥ M₀
                └─────────┬─────────┘
                          │
              Gap on the stated inputs
                          │
           Still open below the G41 cutoff
             outside the covered ranges
```

[G39](g39/README.md) illustrates the left branch. [G41](g41/README.md) explains the right branch and the analytic estimates still relying on paper. [G40](g40/README.md) also allows the missing pair to depend on the list, a possible way to handle maxima where no common pair has been established.

[Follow the stages from G30 to G41](g41/HISTORY.md) or [check the precise cutoff](g41/family/README.md). The comparison involves natural logarithms taken three times. It supplies no fraction of the full conjecture solved.

## Reading order through G29

1. **[G26](g26/README.md)** asks what separate prime tests lose. See the [Boolean cube calculation](g26/D.md) for a concrete obstruction to additive reconstruction.
2. **[G27](g27/README.md)** continues the earlier finite proof with 38 more intervals. This fixes the historical denominator for the G29 comparison.
3. **[G28](g28/README.md)** gives quantitative bounds on missed pairs. Its [written construction](g28/Optimal.md) is used in G29 to place a first term near the last one.
4. **[G29](g29/Theorem.md)** combines overlapping exclusions and identifies four intervals starting at powers of two. The [existence argument](g29/Flexibility.md) and the [formal gap proof](g29/lean/G29Audit.lean) have separate hypotheses and checks.

The [external comparison](README.md) explains which cases already lie within larger published cutoffs. The diagram below describes the earlier proof collection in isolation.

## G21–G25 proof dependencies

~~~text
                     Read the last denominator M
                                  |
         +------------------------+-----------------------+
         |                        |                       |
    Through U               Between U and T          From T onward
         |                        |                       |
    Certified pairs          Can four rows            One pair from
    over intervals           force a gap?              the upper proof
         |                        |                       |
    Gap proved           Yes on [12196d,12220d]         Gap proved
                                  |
                     Two intervals left by G24
                                  |
                  Three more closed subintervals
                    ruled out by the binary test
                                  |
                 Can we rule out every other M?
                                Open
~~~

1. [Finite intervals](finite-proof/README.md) start with a small exact proof and then use Sloan's numerical witnesses. The [new arithmetic](new-ranges/README.md) controls a row of multiples using both the selected and omitted cofactors. The [joined range](lean/Resolution.lean) reaches $U=5^{24}2^{16945}$.
2. [Upper proof](upper-proof/README.md) gives a forbidden pair for each $M\ge T$. The file includes the entire sampling argument. The [definitions of $d$ and $T$](README.md) fix the thresholds used in this package.
3. [Shared factors](new-ranges/Contacts.md) exclude the intervening closed interval. [Recheck](lean/Recheck.lean) states all endpoints explicitly and checks the original question and the independent prime test separately.
4. [Three binary intervals](middle-range/README.md) use another consequence of exact equality. Their separate theorem applies only to the original question.

## Which statement would suffice?

| Question | What a proof must exclude |
|---|---|
| Original gap conjecture | A single covering list with the actual endpoints and reciprocal sum exactly 1. |
| Middle hypothesis H4 of the local reduction | A covering subset of an admissible interval whose reciprocal sum lies on a [specified rational grid](grid/README.md). This subset may omit the prescribed endpoints. |

[`Final.sufficient`](lean/Remainder.lean#L82) proves the implication from the second statement to the first. The converse is unknown here. In particular, finding a set on the grid would still leave the exact sum and endpoints to check.

## Where a new argument would help

* **One set of choices.** [Powers of seven](joint-choices/README.md) give a small obstruction that cannot be inferred from whether each individual site is possible. [Separated rows](separate-rows/README.md) show how larger primes can force matching choices. The remaining difficulty is to guarantee a conflict for every surviving list, including at a single isolated maximum.
* **Shortening a counterexample.** [Endpoint repair](paper/README.md) explains why preserving divisibility through a cut can still leave a hole in the cover. Two different primes may block the two ends. The [concrete example](separate-rows/Control.md) shows the effect of an extra prime.
* **Extending the finite proof.** [A conditional doubling step](negative-results/README.md) needs a supply of witnesses. The [prime-power alternative](prime-power-theorem/README.md) identifies a necessary condition for the conjecture. Neither argument currently supplies the next witness at every scale.

For orientation, G21 denotes the upper proof, G22 the independent-choice criterion, G23 the exact-list work and finite joins, G24 the new continuous range and shared-factor result, and G25 the separated-row test. These are stages of this research. The [progress record](PROGRESS.md) distinguishes local checks from public submissions.
