# Divided determinants in the second norm

[The Lean proof](G41Spacing.lean) gives a finite form of [(11)](../assign/Reduced.md) under explicit support hypotheses. The variables below are actual bounds. The letters $B,C,K,L,U$ are local to this proof.

## From the congruence to a norm

Write $p=(a,a')$, $g_0=(a,a')_{\rm gcd}$, $a_0=a/g_0$, $b_0=a'/g_0$. A row is $x=(h,h',D_0)$ with signed frequencies. Under the coprimality of $g_0$ and $q\Delta D_0$, `reduceDeterminant` cancels $g_0$ from the [nonzero determinant condition](../assign/Moving.md) and gives

```math
b_0 h-a_0 h'=\lambda D_0,\qquad \lambda\ne 0,\qquad q\Delta\mid\lambda.
```

For fixed $\lambda$, `quotientResidue` gives the modular fraction when $D_0$ is a unit. The cross difference is divisible by $a_0$ even without this unit assumption. With $L\le D_0\le CL$ and $|h|\le J$, distinct real fractions have distance at least $a_0/(CL)^2$. Packing them into $[-J/L,J/L]$ gives at most $1+2C^2JL/a_0$ classes. This has the claimed order for $L\asymp D^2$ and $a_0\asymp A/G$.

Equal first fractions force proportional triples. Dividing by the three-way gcd gives one primitive triple per class. The gcd injects each class into $[1,C\gcd(|h|,|h'|,D_0)]$ for **any** anchor row. `weighted` applies Cauchy twice. After summing over outputs, `residualCard` counts denominators using divisors of the nonzero residual. `gcdSum` bounds the signed frequency gcd sum by $4J^2(1+\log J)$.

## Exact scope

`reducedNorm` bounds the sum over outputs of squared norms of combined coefficients by

```math
16K^3(1+2C^2 K)\, C B^2\tau^4 |U|^2 F A^2 J^2(1+\log J).
```

The hypotheses include the following.

- Both products lie in $[A,KA]$, their gcd in $[G,KG]$, with $G,J\ge1$, $A,L,K>0$, integral $C\ge1$, and $JL\le A$. Both frequencies and the difference are nonzero with magnitudes at most $J,J,F$.
- Each product pair, difference and splitting label in $U$ gives a finite set of rows. A row has one output and a weight of norm at most $B$. Each output fixes $\lambda$ within that slice. Repeated contributions require separate labels or a bound on their combined weight.
- At every nonzero contribution both products divide the positive level $z=uv$, and $|t|$ divides the absolute output frequency $|n|>0$. The divisor counts for $z, |n|$ and all nonzero reduced residuals are bounded by $\tau$. `overlap` charges at most $2\tau^3|U|$ slices per output. `blockTotal` gives the bound before this combination.

In the intended application $L$ is the lower endpoint for $D_0$, and $\lambda=n/(\alpha t)$. One can index splittings by their rank for each row. For example, $d_1\mid D_0$ and $D_0$ divides the reduced residual, while $q\mid\lambda$ implies $q\mid n$. Thus each of these two choices has at most $\tau$ possibilities when $\alpha$ is integral. This explains how a small label set can accommodate varying denominators.

The analytic application still requires constructing the slices, verifying all these hypotheses and paying the explicit losses. The spectral estimates and the final gap conclusion remain outside this module.\n\nSee the [combined Lean replay](../LEAN.md).
