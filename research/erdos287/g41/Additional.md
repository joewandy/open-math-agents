# What the new arithmetic checks establish

The [G41 decision](Decision.md) and the [review corrections](Review.md) stand. This supplement verifies four steps on which the **new** estimate relies. The gap result at 8200 still uses the analytic inputs and their application on paper. The assignment at 434 remains open.

## The added verification

| Step | Checked in Lean | Needed from the paper |
|---|---|---|
| [The second square](projection/README.md) | The two target corrections, the signs, the unique common residue, cancellation of both common factors and the resulting phase in (10). The two targets on the intersection can differ. | The initial congruences, unit and disjointness conditions, separation of coefficients and the estimate for dropping a small phase. |
| [The enlarged range](bridge/README.md) | The remaining phase identity for arbitrary free variables after the removal of exterior data. The connection to the equation and divisors in the norm, the reduced level, and the congruences in the second trace. | The inequality enlarging the sum, sizes of the intervals, all analytic transforms and their errors. |
| [Spacing of divided determinants](spacing/README.md) | A finite version of (11) including multiplicities at repeated fractions, the signed frequency gcd sum and the cost of combining contributions at one output. | Construction of the weighted slices and their labels on the full support, with all length and divisor allowances. |
| [The second modular count](trace/README.md) | The common unit and its inverse, reconstruction of the two rotations, all four cases for the two product differences, and the average over the first auxiliary modulus. | The Fourier window sizes, the weight attached to each term, the two spectral estimates, and their use in the full sum. |

The separation between actual and enlarged terms matters. Apply the one-row correction to actual records, remove the phase common to the whole inner sum, then enlarge the nonnegative square. New points need only the surviving unit conditions. Assuming they all have the original short pair would introduce an extra condition. The [separate proof](bridge/G41Bridge.lean) verifies the reduced identity on this larger domain.

## Matching the bounds

For [the norm](assign/Reduced.md#a-spacing-bound-for-divided-determinants), fix the small intersection and allocation. A given $a,a',t,h,h',D_0$ has a fixed $\lambda$ and $n=\alpha t\lambda$ when it contributes. Both $a,a'$ divide $uv$, $d_1$ divides $D_0$, $D_0$ divides the nonzero reduced residual, and $q\mid\lambda$. The two main splits, $d_1,d_2$ and $q$ can therefore be indexed by their ranks in at most $\tau^4$ choices in all, using the common divisor bound in the spacing proof. Other labels and weight bounds must be paid separately. This part of the label cost contributes at most $\tau^{12}$ including the displayed $\tau^4$ in that proof. This indexing is for bounding norms only. The exceptional trace retains the individual auxiliary moduli and divisibility tests.

For [the count](assign/Reduced.md#column-at-the-second-cusp), at fixed $b=\Delta b_0$, signed difference $t$ and remaining data, sum on $q\asymp Q$ before applying the lower bound $\Delta QD_0$ on the first additive denominator. Relative to the uniform bracket in **averageCount**, this costs at most a constant times $|\alpha t|\tau(b_0)/D_0$. The two actual dyadic sums of $1/d_i$ cost bounded factors. The second denominator pays for its own choices. Summing $1/c_*$ in a block of $b$ costs $O(G/A^2)$. Keep the factor $D^4$ in the first term and the intersection allowances in [Review](Review.md#corrections-and-conventions). These substitutions are the paper comparison with the explicit finite bounds. The statements in Lean allow the actual window and label sizes to appear in the cost.

## Verification boundary

The [combined Lean check](LEAN.md) includes these four modules and all 60 of their named reports. Two AI readers checked the correspondence between the finite statements and the paper under the compilation assumption. The reader of the first phase calculation identified the importance of the larger domain. The [bridge](bridge/README.md) supplies the surviving identity without assuming an exterior record.

The earlier [finite tests](checks/phases.txt) retain value as controls. For example, they expose what breaks on using the same unit twice. They exercise only the default target on the first stripped auxiliary modulus. The symbolic phase argument allows the combined target there to be arbitrary under the explicit compatibility and correction hypotheses.

**Remaining uncertainty.** These are verified implications for arithmetic expressions and finite sums. There is no complete machine-checked deduction of the six moment inequalities for the chosen forms. In particular the analytic passage to the two traces, the power savings on the entire coefficient array, and the numerical integral implementations still require separate justification. The evidence does not establish a gap at 434 or resolve Erdős 287 in general.
