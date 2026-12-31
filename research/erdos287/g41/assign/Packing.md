# Fitting the complete signed comparison

Use the labelled marks and two ranges of the [signed sieve](../../g35/Prices.md), at the levels certified here. All endpoints are closed for bounds. The arithmetic products retain their specified strict or half-open tests.

## The two copies are different variables

Write $x$ for the endpoint of the prime or product count. Put

```math
A=.8998,\quad u=(1.8998-2b)/3,\quad
 \tau=u+A-2b,\quad \eta=.02499,\qquad w=\nu-.025-.000002.
```

First measure the slots in base $X$. Set aside the separate short divisor through $X^{.000004}$. The goal is one $W\in[w,w+\eta]$ and a partition of the remaining slots satisfying

```math
s\le W,\quad r\le b-W,\quad d\le u,\quad f\le A-2W,\quad d+f=2r.             \tag{13}
```

Here $s$ is kept common across the first square. Every other slot goes into $r$. A slot of size $p$ there contributes $(2p,0),(p,p)$ or $(0,2p)$ to $(d,f)$ according as it goes inside the second square in both columns, in one column, or in neither. The two prime variables in a doubled slot are separate instances of that slot after opening the first square. No prime variable was repeated in the original divisor.

For the direct count use the short exponent of [Preparation](../../g39/Preparation.md), so $.065\le\nu\le1/3$, and $w\in[.03998,.30834]$. Set $z=4/68$. After marks of total size $t$, the decreasing Rosser list obeys the two-bin test at $b-t$, meaning that the sum of all preceding list items plus twice the current item does not exceed $b-t$. For the upper list this follows from the odd cubic tests and order. For a nonzero lower list use the even cubic tests and the first item bound $2z\le b-t$. If the parameter is below two the negative term is dropped. The reduced positive endpoint never poses a larger demand. Apply this separately to each term of the signed inequality.

Suppose the marks alone fit (13). Take $X_1=W-s,\ G=b-W-r,\ Y=u-d,\ Z=A-2W-f$ as residual capacities. They obey $X_1+G=b-t$, $Y+Z=2G+\tau$. The [completion proof](../reverse/Packing.md#completing-a-prefix) applies whenever $\tau\ge0$ and all further items are at most $\tau+2\eta$. In particular $W$ may change until the end, keeping the placements already chosen. For $b\le.57158$,

```math
\tau+2\eta\ \ge\ .05883333\ >\ 4/68.
```

For the smooth-factor alternative use the independent test that the marked positions split under .185 and .405. The remaining total capacity is at least $b-t$, so the ordinary two-bin test completes the list.

The reversed upper list uses $b=.56986$, with no preassigned marks on that side. Use the smallest bin in its full factorization as the distinguished prime. For every negative profile it lies in bins 4 through 14. Thus $.0588<\nu<.221$, even after changing log base and normalizing the product in the narrow boxes of [G39](../../g39/marks/Distribution.md). In particular $w\in[.033,.225020]$. The [separate prefix proof and interval replay](../reverse/Packing.md) give (13) throughout this range. The product version needs no smooth-factor alternative.

## From (13) to the actual moduli

Use the dyadic slots of Preparation. At any one witness to the support in the box apply the preceding arguments in base $X$, using the specified $\nu$ already in the counting scale. Choose the placement and $W$ once on that box. For any unshared slot assigned once inside, designate which column receives it now. There is no test of the success of the placement left in a coefficient. The disjointness, squarefreeness, ordering and Rosser inequalities, including the level times the mark product, are the original tests. Each slot at another point is bounded using twice its witness value. Moving to base $x\ge X$ only shortens these upper bounds. For both copies together the total enlargement costs less than $10^{-7}$ in each sum, by $10^{13}\log 2/V<10^{-9}$. The same allowance covers dyadic reboxing of the products.

Partition the unshared slots into four types according to membership in the two inside sets before the first square. Use the interval Fourier separation of Preparation also for joint product boxes, so that the main coefficient factors over the types. For each column the corresponding types can then be grouped as inside and outside, using the preassigned choice. Dyadic bin lengths shared between copies are taken before this regrouping. A slot with an arbitrary coefficient stays intact. Small common divisors are stripped only after opening the square as in [Moving](Moving.md). Requiring the same inside product in both columns would give different capacities.

For Type I put the short divisor in the second bin. The two actual lengths are at most .185001 and .406, with sum below .57452. The [smooth calculation](../spectral/Costs.md#domain) thus applies. In Type II put the short divisor in the unshared product outside both inside sets. Write $\rho=W-w$. From the squarefree auxiliary modulus greedily form a product of exponent at most

```math
.025-\rho-10^{-9}
```

in base $x$. Take primes in a fixed order until adding the next would exceed this, or use all. The threshold is positive. Every auxiliary prime is at most $X^{10^{-14}}$, because the polynomial has the individual coordinate bound $\exp(10^{-14}V)$. For dyadic lower lengths of the two products, this gives

```math
\sigma\le.025-\rho,\quad \epsilon\le\rho+2\cdot10^{-9},\quad
 \theta=\sigma+\epsilon\le.025 .
```

Indeed a nonempty remainder requires that the first product reach within $10^{-12}$ of its cap. The choice and the joint root weight on these products may stay together outside the main factors. In particular the two copies in the first square agree on the common part only.

Use $s,r,d$ now for actual dyadic lengths, including the short divisor. In the notation of (9),

```math
s+\sigma\le\nu-.000001,\qquad
 B=\nu+r+\epsilon-.025\le W+r_{\rm slots}+.000007,\qquad
 d\le d_{\rm slots}+.0000001 .
```

Consequently $B<.57452,\ d<.342$ and

```math
2B-d\le 2W+f_{\rm slots}+.000015\le.899815,\qquad
 2B+3d\le 2b+3u+.000015\le1.899815.
```

For the first inequality bound each positive contribution to $2r-d$ directly by the outside-slot sum on the witness plus the short divisor twice and rounding. No lower bound in the new base for an inside slot is required. The original large-block cutoff $\xi+\theta\ge.5-.8(5\cdot10^{-11})$ loses bounded dyadic factors only, so $X_0\ge.47499999995$. Moreover $B-X_0=\nu-s-\sigma\ge.000001$. This proves the full domain for [Moving](Moving.md) and [Reduced](Reduced.md), including when the auxiliary modulus is one. Smaller blocks use the character estimate.

## Fixed table and checks of the search output

The [table](signed.json) gives the empty coefficient one and 539 nonempty coefficients in units $10^{-8}$. Its header contains search parameters .5745 and 3.58. Neither number is used as a proved level or rate. The [earlier design attempts](../Challenge.md) explain why the final placements matter. Verify the fixed table and reversed cover with `bash g41/verify.sh` from the collection root.

The [C++ search](trace.cpp) supplies a vector of levels. Read the vector in Python enumeration order. The [replay](replay.py) checks every retained cell or an immediate componentwise larger neighbour at the same level. Strict increase in an integer grid coordinate ends at one of the checked cells. A placement at upper endpoints works at all smaller marks, and the tail uses the two-bin test with the **actual** remaining level. There are 767 cells requiring the explicit placement check. For any chosen shared subset of marks sum the others to $r$. Maximize $d\le u$ over all subsets of two copies of each of those others. This minimizes $f$. The permitted interval of $W$ is then

```math
[s,\min(b,(A+d)/2)-r].
```

Check the union of the corresponding $w$-intervals, lowering the left ends by $\eta$ only for nonempty intervals. Flooring the upper capacities is conservative. This proof depends on no optimality property of the search.

For the direct value use the [G23 directed calculation](../../g23/weightedmu/README.md), with the new constant level on each labelled cell. It needs $1\le(b-t)/z\le10.625$, checked by the upper mark sums and $b\le.57158$. Logarithmic mass is rounded up for positive terms and down for negative terms. Replacing the conditional log measure inside each subcell by uniform measure increases the signed cost by monotonicity. The delayed curve integrals use convex upper and concave lower interpolation on their smooth parts, with zero for the lower curve on a segment crossing 2. For the reversed value use the [profile and permuted-vertex bound](../opt/README.md) for $1\le t_*\le1+10^{-10}$. The [full replay](full.txt) matched across two fresh sandboxes, including the level digest. It gives

```math
\mu\le3.273362,\quad \text{absolute logarithmic volume}<3.1,\qquad
 \nu_{\rm correction}\le.035254 .
```

All 3,653,461 cells have placements, including every positive one. Among 31,498 lower-face and 120,290 interior profiles, 8,891 and 35,034 respectively need a positive correction. The calculation covers every profile of total exponent in this range. The largest negative magnitude in table units was 312302848295, or below 3124 in ordinary units.
