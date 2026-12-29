# What remains between the proved ranges

[Overview and definitions](../README.md) · [Roadmap](../ROADMAP.md) · [Lean statements](../lean/Recheck.lean)

With $U=5^{24}2^{16945}$ and $d,T$ as in the overview, [`Final.actual`](../lean/Remainder.lean#L45) leaves two strict intervals for the original problem.

$$
 U<M<12196d\qquad\text{or}\qquad 12220d<M<T.
$$

All four boundary points are accounted for. The theorem allows us to focus on this region even though we know more about some maxima inside it. [`Final.h4`](../lean/Remainder.lean#L76) and [`Final.sloan`](../lean/Remainder.lean#L79) restrict the independent prime questions to the same two intervals. The [covering-set criterion](../grid/README.md) describes their extra demands.

## Three further closed intervals for exact sums

For each $a$ in $\{19937,21701,23209\}$, set $n=2^a$. [MiddleRanges](../lean/MiddleRanges.lean) establishes the gap throughout

$$
               n\le M\le\left\lfloor 2718n/1000\right\rfloor.
$$

Each interval lies in the second region above. Its lower endpoint exceeds the 17,490-bit endpoint $12220d$ and its upper endpoint is below $T$. These three results are separate from the joined theorem.

For $M<3n$ the only possible multiples of $n$ are $n$ and $2n$. If selected, $2n$ would be the only selected multiple of $2^{a+1}$, impossible after clearing denominators and reducing modulo 2. That leaves $n$ as the only possible multiple of $2^a$, so the same argument excludes it. Also $n-1$ is prime in the three cases by [Lucas–Lehmer certificates](../lean/MersenneProofs.lean). Its possible cofactors 1 and 2 have cleared nonempty sums 1, 2 and 3, all below the prime. Thus $n-1,n$ are consecutive omissions. The full reciprocal sum above $n$ is bounded by $\log(2.718)<1$.

At $n=32$ and $M=80$ the distinction is visible. The independent binary test with a common denominator divisible by 64 allows 32 alone. The exact identity excludes 64 and then 32. [SecondDigit](../lean/SecondDigit.lean) proves this mechanism. Other independent rows could still produce a contradiction. No failure of H4 follows.
