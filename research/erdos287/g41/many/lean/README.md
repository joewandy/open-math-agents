# Finite deductions for the G41 count

See the [combined Lean replay](../../LEAN.md).

## From the six inequalities to many arguments

[G41Many](G41Many.lean) uses the same six finite estimates as [G41Score](../../lean/G41Score.lean), with nonnegative weights and $T\ge35$. For a sample argument $n$ write $C=\sum_{g=0}^{10}f(n,g)$, $H=\sum_{g=0}^{10}f(n,g)^2$, $F=C^2-3H$ and $v=wP^2$. In the [paper argument](../Proof.md), $w=1/(N_* I^k)$.

* **surplus** proves $\sum_n v_n F_n>1$ by expanding the square of $PC-TP-Q$. The proof keeps the lower bound $.001T^2$ before the final comparison.
* **occupied** proves that each positive score admits nonzero groups at an index difference from three through eight.
* **positiveCount** assumes $v_n\ge0,\ F_n\le k^2,\ \sum_n v_n F_n>1$. For $U=\{n:F_n>0\}$ it gives $k^4|U|\sum_n v_n^2>1$. It rescales the weights by $1/(20\sum_n v_n F_n)$ to apply [G39's finite count](../../../g39/count/Repeated.lean).
* **repeated** allows any assignment of a label pair in a finite set $E$ to each $n\in U$. If $b$ is a natural number with $k^4|E|b\sum_n v_n^2\le1$, some label pair occurs more than $b$ times.

## From arbitrary sites to missed pairs

[G41Charge](G41Charge.lean) uses [G38's rational denominator lemma](../../../g38/lean/G38Defect.lean). It assumes $A\subseteq[2,M]$, $d>0$, and $d\sum_{a\in A}1/a$ is a natural number. The denominator may be reduced or unreduced. Fix any real cutoff $B$. Assume that each site $x$ has a prime divisor $p_x>B$, with distinct primes across all sites. The [good prime](../../../g32/lean/G32Core.lean) conditions are $M<p_x^2$ and $m!\,m<p_x$ for $m=\lfloor M/p_x\rfloor$.

**siteCharge** bounds the number of selected sites by $\omega_{>B}(d)$, computed by filtering the actual distinct prime factors of $d$. For disjoint adjacent pairs indexed by left endpoints $Y$, **edgeCharge** proves

```math
|Y|+\#\{z\in Y:z\in A,\ z+1\in A\}
 \le \#\{z\in Y:z\notin A,\ z+1\notin A\}+\omega_{>B}(d).
```

If $M\in A$ and $\min A<z<z+1\le M$ throughout $Y$, **inSpan** gives $|Y|\le g(A)+\omega_{>B}(d)$, counting all adjacent pairs strictly inside the span with neither site selected. No sieve hypothesis or fixed multiplier is needed for this part.

## Verification boundary

The six moment estimates, pooling of classes, concentration estimate, correspondence between labels and sites, construction and size of the disjoint family, onset, and deduction of the start bound from reciprocal mass remain paper arguments. The two files formalize separate implications.
