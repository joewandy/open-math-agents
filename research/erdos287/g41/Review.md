# G41 · Corrections and review scope

These corrections form part of the [paper argument](Theorem.md). The assumptions include the cited spectral results and the finite calculations. This edition also applies the corrections at the points of use.

## Corrections and conventions

### 1. Sieve expectations

In the reference to Bordignon, Johnston and Starichkova in Theorem, **use [G39 Sieve (L1)–(L7)](../g39/Sieve.md) for the expectation estimates**. The citation of Proposition 13 as a required input was too broad. Its table, numerical tails and numerical induction factors are unnecessary. G39 identified a problem with the printed numerical argument, without claiming a table value was false. The independent local densities after the short tilt and for the long sieve obey (L1) with $1+10^{-15}$ by the same product estimates, now with $Z=2^{k^{3/2}}$. Keep the earlier corrections in [the G39 marked review](../g39/marks/Review.md), including the reciprocal totient bound. The weights and their allowed signs have not changed.
### 2. Smooth sum

In applying the last section of [Smooth](../g39/Smooth.md), use $2\theta+s-m\le-.009$ at the new maximum $\theta=.025$. Its old bound $<-.020$ need not hold. This is the exponent of the zero determinant. The needed saving is much smaller. Also $h_*-r\le-.034$, and use .008 for the dual lower exponent as already specified in [Costs](spectral/Costs.md). For a direct alternative on the nonzero determinant take Peng's positive cutoff **before** expanding the smooth square, as in the last section of the G39 marked review. Use the fixed choice of (22) on the logarithmic lengths $(\theta,2r,r+h_*,s,1-m)$. The dual length is below the level by at least .002 since $s+m-1-\theta\le r+2s-1+.000001\le-.002998$. The third is below it by $m-s\ge .059$. The argument at maximum frequencies has exponent $1/2$. After charging the prefactor and the coefficient norm the two exponents for this application are

```math
2\theta+2r+(s-m-1)/2+\frac7{64}(2s-\theta)_+\le-.0206855,\qquad
 2\theta+r+s/2-1.5m\le-.259499 .
```

The second is the zero Fourier frequency in this application, distinct from the earlier zero determinant. These bounds leave the stated power allowances intact. The check **smoothFixed** in [G41Trace](checks/G41Trace.lean) uses the new domain.
### 3. Fourier window

In the annular argument of [Reduced](assign/Reduced.md), take the sizes of the actual stripped factors and $q_*=\Delta q$ **before** identifying a large Fourier coordinate. Equivalently enlarge $10^6\,2^j(1+|u|+|v|)$ in both bounds for the representatives by the allowed intersection factor, including the size of $\Delta$. This factor is not a numerical constant. The stripped factors and $\Delta\le E_{.07}$ change the scales by at most $E_{.1}$ in total. The resulting fixed powers of $E_{.1}$ fit the $10^{-8}$ allowance by [G39 Spectral](../g39/Spectral.md). The annular sum still has decay $2^{-8j}$ against growth $2^{(4+8t_0)j}$. Keep the real, smoothly tapered, signed unit window even before the two modular detections. Its restriction to the integers is a singleton. Replacing it by a point mass before applying Poisson would invalidate this estimate.

## What was reviewed

Several AI readers examined different parts of this argument under a common operator. They can share mistakes. Their reviews covered the two projections and determinant cancellations, the spectral inputs and their application at the two cusps, the arithmetic estimates and signs, the counting argument, and the transfer to the G40 comparison. They treated the named external estimates as inputs. No independent human mathematical review or end-to-end formal verification is claimed.

The spectral reading used [Peng v1](https://hexagonmath.org/pdf/2612.00039v1#page=26) and [Pascadi v2](https://arxiv.org/pdf/2404.04239v2#page=13). Their PDF SHA-256 values were `4539cd7a020dcd498ed8d6c4b0d6f53327f957b6a409e32ae028e4b9e2785915` and `edad29cd0daa1cddcc61265803261ca246136f0ef8427deab9548f4518fa67a6` respectively. The [other paper by Pascadi](../g39/Sources.md) has a different identifier. No external PDFs are bundled.

## What was computed

* The [first replay](assign/full.txt) covers 3,653,461 labelled cells on nine levels with none omitted. It checks 767 maximal placement cases, the full table including the empty coefficient, 31,498 profiles on the lower face and 120,290 in the interior, with 8,891 and 35,034 negative coefficients respectively. The directed price including .00050 is at most 3.397637666525209848. The [second integration](second/README.md) shares the table and emitted levels, with independent integral calculations giving 3.397152340928007806. Use the weaker **3.397638794** obtained by rounding the component bounds upward. The [reversed prefix](reverse/verified.txt) covers .033 through .225020 at .569860. The [rational scale check](scale.txt) gives the surplus above .0010195. Its first development test compared the repeated-factor loss to a stronger saving than was needed. The actual test uses $1-4/68+.025<.98$. Independent launches of the final scale and price checks agreed.
* The [finite phase control](checks/phases.py) starts with the original congruences. Its [results](checks/phases.txt) include 7,734 comparisons, 880 zero determinants and 6,024 with different intersection targets. In 3,000 cases an extra crossed coprimality condition would wrongly discard the case. Wrong signs and removal of either divisor in the phase give mismatches. A second test covers 59,740 pairs of trace representatives, 59,738 at reduced level, including both exact products and just one exact product. Replacing the inverse by the same unit breaks the product test on 2,132 cases. A development fixture failed the unit precondition before that comparison. After correcting the fixture two fresh runs agreed byte for byte. These controls stress identities, not cancellation.
* [Lean 4.33.1](lean/README.md) checked the arbitrary tail completion at a single shift, scalar price and score, and the implication to the original gap from six bounds and explicit geometry. The [additional algebra](checks/G41Trace.lean) checks slot lengths, the identities in the cost of both traces, guard inequalities, ordinary and exceptional prices on both branches with shorter windows, and the alternative smooth calculation. See [Lean coverage](LEAN.md) for the declarations and scope of the replay. The [finite counting results](many/lean/README.md) and the [modular argument](trace/README.md) address other steps.
* The [G40 comparison](compare/README.md) uses every permissible trial for its lower bound and a separate maximization for its upper bound. The [family result](family/README.md) proves existence by induction and compares the two cutoffs with integers. Only the gap conclusion in that file invokes the analytic theorem.

The [replay instructions](REPRODUCE.md) separate finite calculations from Lean. Neither constructs the analytic data at the required scales or establishes the distribution estimates. The conclusion for every maximum above the cutoff depends on the written argument. The assignment at 434 remains open.

## Limits on the spectral comparison

In the two-copy placement we may orient the larger inside product toward the first column before opening the square. The two original summands have identical ranges and the two placements are interchangeable. This ensures $d_1^*\ge d/2$ before stripping the small intersection. Then $U$ is greater than one by a fixed power since $d>.05$ and $2d_1^*-\log_xG_1\ge d_1^*$ up to the small length allowances. This convention also permits a direct comparison with the domain of the [earlier physical truncation](../g39/signed/Application.md). That earlier formal calculation gives a bound on a combined sum. It cannot by itself supply the new estimate with a different second column. G41 still invokes the named parts of Peng's spectral proof and the normalization from Pascadi. No claim is made that the G39 formal checks certify those new steps.
