# The simultaneous composite pair estimate for G41

**The 1.078 inequality is open on the actual integers.** Under the single-label paper inputs, the best full upper estimate in this investigation is **1.568850**. For prime separation alone a revised argument raises the sufficient threshold to **1.188**. The difference is a gap in the available estimates. The actual ratio has not been measured.

## The population and the two normalizations

Use [G41](../Theorem.md) with the [common exceptional-prime reservation](../alternate/reserve/Removal.md) and the [same 150 coefficients](../direct/checks/marks.json) as [the previous reduction](../direct/Coupled.md). Every statement about the progression is for each maximum at or above the original G41 cutoff. At each integer $n$ in the chosen class, the form values satisfy
\[
        c_iT_i(n)-c_jT_j(n)=h_i-h_j.
\]
$F_r(t)$ is the positive part of the signed divisor score on squarefree products of $r$ primes all above $X^{4/65}$ and zero elsewhere. Write $F=F_2+F_3$. Use $\langle f\rangle=\sum_n P(n)^2 f(n)/(N_0 I^k)$, $M_F=\langle\sum_iF(T_i)\rangle$, $H$ the mass of all prime hits and $T=kd$ the harmonic prediction for $H$. Keep the diagonal separate. With ordered pairs,
\[
 W_{rs}=\left\langle\sum_{i\ne j,\ g_i=g_j} F_r(T_i)F_s(T_j)\right\rangle,
 \qquad W_F=W_{22}+2W_{23}+W_{33}.
\]
The two products must occur at the same integer. There are $k(k/11-1)$ possible ordered pairs of labels. We use the exact denominators below without renormalizing the total weight, omitting empty groups or assuming conditional independence.

| Comparison | $11 W_F/T^2$ | $11 W_F/M_F^2$ |
|---|---:|---:|
| Sufficient via the lower mass for the requested inequality | 6.42169 | 1.078 |
| Previous sufficient separation bounds | 6.44 | 1.078 |
| Sufficient with the four new mixed moments | 7.10 | 1.188 |
| Full upper estimate from two-way switching | 9.345704 | 1.568850 |

In the first row the left bound implies the right one. In the second and third rows the right bound implies the left one. These are one-way implications using $2.44073H\le M_F\le 2.444032H$ and $.99999T\le H\le1.00001T$. The fourth row gives two upper estimates.

## What changed

1. [A second polynomial](projection/README.md) recovers at least $2.23H$ from a square previously discarded. If no two prime hits have group difference 3 through 8 at a common integer, the weighted sum of squared group composite scores per prime hit must then exceed 24.55198948. This gives the new sufficient bounds. The [Lean proof](formal/README.md) derives the separation and large-maximum gap implications conditional on the estimates.
2. [Switching](switch/README.md) retains one complete factorization and tests divisors on the other. A two-way inequality improves the first ceiling of 12.088130 to 9.345704 in $T$ units. Even ideal marginal pricing of that particular positive comparison has a floor above 7.1588. It loses information when a prime and a product of two large primes pass exactly the same short tests.
3. [Using the shift](shift/README.md) bounds the contribution of least-prime log sizes within $\epsilon$ of any prescribed 1-Lipschitz graph by $1355\epsilon$ in the observed-mass ratio for $V^{-1/2}\le\epsilon\le.001$. The contribution when both least sizes exceed .4999 is below .00021. These use the full denominator and concern intersecting sets, so do not add them or deduct their upper bounds from another upper estimate.
4. [Signed residuals and comparisons](signed/README.md) distinguish what is missing from the short tests. A comparison preserving the single-label data and passing the centered short tests exceeds 1.1938 while paying more than .1353 occupied groups per prime hit. It loses the exact common integer. A proof that controls prime separation directly might bypass both numerical pair tests.
5. [RW checks and literature](rw/README.md) record the conditional arithmetic, refinement, features, counterexamples and screened external approaches.

## Remaining work

For a specific open target, take the band $|\log_X p-\log_X q|\le10^{-6}$ on the least primes of the two products. Its contribution is at most .001355. An upper bound of **1.076645 on the complement** would prove the requested 1.078. The weaker **1.186645 on the complement** suffices for separation with the new mixed moments. Both use $11/M_F^2$ times the restricted ordered sum. The main missing control is over a broad region, even among products with two factors on each side. An estimate retaining a complete factorization on one side and averaging the exact shifted residue on the other would address this gap. The narrow-band calculation alone cannot cover it by finer subdivision.

All analytic inputs and new paper arguments need independent review and formalization. This route uses neither a spectral distribution result nor the generalized Riemann hypothesis. It leaves the original proof with external inputs, the middle range and any submission unchanged.

## Reproduction

Run the following in the extracted research directory with the pinned workers.

    bash g41/pair/check.sh

The script compares all six arithmetic and diagnostic outputs and the fresh Lean build with the saved records. The optional searches are in the corresponding notes. The new Lean check compiles 43 modules, prints 34 pair axiom reports and runs 20 dependency audits. It reuses the pinned Mathlib binaries. This is separate from the previously completed verification of the original proof with external inputs.
