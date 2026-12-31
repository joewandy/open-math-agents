# What has actually been covered?

**The old first interval is covered for exact unit sums.** In the releases checked on 30 December 2026 the longest continuous lower range comes from Vasil Zakiev. A separate result by Sloan gives a smaller upper bound on any counterexample and treats an integer relaxation. These are different statements. Neither source reports a solution of Erdős 287.

## Literal statements and reproducible comparisons

Use $M$ for the largest denominator and reserve $B$ for the end of Zakiev's published certificate. Put

```math
t=1650572839673^{541},\quad z=2t,\quad
 B=\lfloor16t/3\rfloor,\quad c=2718281828/10^9.
```

* [Zakiev v1.4.0](https://github.com/wargoblin/erdos-287-lean/releases/tag/v1.4.0), 30 December. [finite287Exact](https://github.com/wargoblin/erdos-287-lean/blob/f675c6b0b19cce968dee177bf560ca7980c01ace/Lean/Erdos287.lean) is about **all** strictly increasing lists of at least two naturals starting above one with real reciprocal sum one. It gives maximum gap at least three through $B$, inclusive. The power-of-two corollary is weaker. [Construction](https://github.com/wargoblin/erdos-287-lean/blob/f675c6b0b19cce968dee177bf560ca7980c01ace/EXPOSITION.md) and [author's checks](https://github.com/wargoblin/erdos-287-lean/blob/f675c6b0b19cce968dee177bf560ca7980c01ace/VERIFICATION.md) describe 17,455 rows. The method credits Wankang Chen. This is a finite certificate with no theorem supplying the next row.
* [Sloan, 29 December](https://github.com/sloan111/open-math-agents/blob/b02d7595d7f590ced9a4f750cbacb2d162cdbc01/research/erdos287/day29/report.md), §§1–7, 25. Write $U$ for [the exact integer](https://github.com/sloan111/open-math-agents/blob/b02d7595d7f590ced9a4f750cbacb2d162cdbc01/research/erdos287/day29/data/sharper.txt). Sloan used an **earlier** Zakiev release, a further chain, and a stronger last-row obstruction. [Display29](https://github.com/sloan111/open-math-agents/blob/b02d7595d7f590ced9a4f750cbacb2d162cdbc01/research/erdos287/day29/bonus/Display29.lean) makes the H2 equivalence unconditional and takes the earlier finite result as an explicit premise for the necessary conditions on lists. The [verification record](https://github.com/sloan111/open-math-agents/blob/b02d7595d7f590ced9a4f750cbacb2d162cdbc01/research/erdos287/day29/verification.txt) distinguishes the new Lean 4.36 check from the prior Lean 4.33.1 objects. Neither outside Lean build has been replayed here.

For the upper end, put

```math
J=26\left\lceil e^{1914885}/26\right\rceil,\quad
 V=\left\lceil\exp(J^{35J^2})\right\rceil,\qquad
 V_*=\left\lfloor679\lceil 0.368V\rceil/250\right\rfloor.
```

Sloan's necessary conditions include $U<M,\ M+1<V_*$. The second condition allows at most $V_*-2$. On combining the outside statements the lower condition strengthens to $B<M$. The extra unit at the top comes from the same actual list giving a candidate also at $M+1$. The upper cutoff improves the old formal G21 threshold $T$. Indeed $1914885\le\log J<1914886$, giving $3800000<\log\log\log V_*<3900000$, whereas $\log\log\log T>10^{12}$. For example use $V/2<V_*<V$ and bound $\log\log V_*$ between $34J^2\log J$ and $36J^2\log J$. The much smaller [G23 weighted estimate](../g23/weighted/README.md) has additional paper assumptions. Keep that separate from these formal statements.

Exact comparisons use all digits and integer division. With $R=29\cdot1066001^{849}-1$, $d=1+2675\cdot 2^{17000}\operatorname{lcm}(1,\ldots,320)$, the order is

```math
R<6170d<12196d<12220d<14561d<U<B,\qquad
 2^{21959}<B<2^{21960}.
```

Here $U$ has 6,064 digits and $B$ has 6,611. Both cover the entire old first interval, the detached band and G29's wide band for the **gap**. The binary interval at 19,937 is below $U$, and that at 21,701 is below $B$. The full intervals at 23,209 and 44,497 lie higher. These comparisons do not establish priority for either of the latter two.

[G29](../g29/Theorem.md) measured $(6026d-1)/(12196d-R-1)$, between 49.409% and 49.410%. This was the fraction of the **historical** first interval in its wider exclusion, including unattainable integers. Its [written construction](../g29/Flexibility.md) also guarantees a start at least $M/3$ for more than 49.19% of that same original population. A theorem about the maximum gap alone does not imply existence with a prescribed start. The G28 quantitative estimates on numbers of missed pairs are distinct as well.

## Why H2 needs its own check

For a fixed cap $N$, let $D=\operatorname{lcm}(1,\ldots,N)$. Sloan's candidate consists of $2\le A\le N$ with $\sum_{i=A}^N 1/i\ge1$ and a subset $S$ of that interval meeting every adjacent pair and satisfying $\sum_{i\in S}D/i=0\bmod p$ for every prime $p\le N$. Neither endpoint is required in $S$, and its selected mass need not equal one. A counterexample gives such a candidate, even after extending the upper endpoint by one. The converse does not follow. H2 is equivalent in the cited development to absence of candidates for **every** $U<N<V_*$. A new exclusion on a subinterval still leaves this universal assertion open.

A pair $x,x+1$ absent by the prime tests suffices if $x+1\le N\le cx$. Indeed $A\ge x+1$ would leave even the full interval with mass at most $\log(N/x)<1$. For an actual list, absence also excludes **starting** at $x+1$, so the same reasoning works through $c(x+1)$. The difference is material when using an exact right endpoint. The G29 binary argument also uses two successive powers of 2. A test on only the highest power does not automatically transfer that argument to H2.
