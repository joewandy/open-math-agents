# Exact lists exist throughout the test family

**Every maximum $42\cdot30^r$ for an integer $r\ge0$ occurs in an exact list.** No analytic estimate is needed for existence. For the special family $N_a=42\cdot30^{2^{2^a}}$, the new uniform gap theorem applies exactly when $a\ge8191$, an improvement of **3,172 integer indices** over the previous uniform cutoff. These are comparisons of sufficient conditions. No failure of the gap statement at smaller indices follows.

## Construction

Start with the increasing list $(2,3,7,42)$. Its reciprocal sum is one. Replace the last denominator $N$ with

```math
2N,\quad 5N,\quad 6N,\quad 10N,\quad 30N .
```

The replacements strictly exceed all the old entries, and their reciprocal sum is
$(15+6+5+3+1)/(30N)=1/N$. Thus induction proves the claim. This list starts at 2. The distinction matters because the separate assertion about starting at $9N/25$ uses [G40](../../g40/Assigned.md).

## The two cutoffs

Let $R(j,m)=10000j(11\cdot2^m)^2$, $H(R)=2^{2^R}$. Use the [G41 proof](../Theorem.md) with the [corrections](../Review.md), and compare with [G35](../../g35/Theorem.md) and [G39](../../g39/marks/Return.md). Their all-start cutoffs are as follows.

| Argument | Bound checked with integers | First $a$ with $N_a\ge H(R)$ |
|---|---|---|
| G41 | $2^{8190}+3\le R(4083,4079)<2^{8191}$ | 8191 |
| G35 and G39 | $2^{11362}+3\le R(5669,5665)<2^{11363}$ | 11363 |

Indeed if $2^b+3\le R\le2^{b+1}$, let $r=2^{2^a}\ge2$. Then

```math
2^r\le 42\cdot30^r<2^{8r}.
```

For $a\le b$, $8r=2^{2^a+3}\le2^R$. For $a\ge b+1$, $2^R\le r$. This decides membership without expanding a tower. So $8191\le a\le11362$ is exactly the set of newly covered indices in this comparison. There is no assertion that every index was previously open by every other method or that this family exhausts the new interval. The paper theorem covers **all integer maxima** from the cutoff onward.

## Check

In [G41Family](G41Family.lean), **ordered** proves existence of an increasing list for each exponent $r$. The comparisons **current**, **prior**, **newlyCovered** and **size** include both ends of the interval. **useThreshold** takes the analytic gap conclusion as a premise. The code never needs to construct the tower or enumerate the list at an assigned exponent.

See the [combined Lean replay](../LEAN.md).
