# Two columns with a common class

This is the first square in the Type II alternative in [Preparation](Preparation.md). Use real exponents there, and set

```math
N=x^\nu,\quad M=x^{1-\nu},\quad A_1=x^d,\quad E=x^f,\quad R=A_1 E,\quad
 S_0=x^s,\quad Q=x^\theta,\quad S=S_0 Q .
```

These $M,N,S_0,S,E$ are local lengths. The three main bins are $s_0\sim S_0,a\sim A_1,b_1\sim E$. Use $r=ab_1,\ s'=s_0 q$. With $A/B'$ the rational target set $\mathfrak a=A\ne0$. Write $m=B'm_0$ for the long variable after scaling and $n$ for the short one. Their physical lower endpoints $M_1,N_1$ differ from $M,N$ by factors between $E_{.021}^{-1}$ and $E_{.021}$. Their upper to lower ratios are below 2. On (7) and on the large blocks,

```math
S\le N x^{-.000001},\qquad
 SR\le x^{.019+.553006},\qquad SR/M < x^{-.05}.                  \tag{9}
```

The argument up to the remaining nonzero sum works with $SR\le x^{.610}$ also, preserving the other two inequalities.

## What is on the outside

First split $n$ by unit class modulo $F$. In both terms this determines one reduced class of $m_0$ modulo $F$. Keep that restriction and the rescaling in the long coefficient. In a fixed class write $\beta(n)$ for the truncated short coefficient. For fixed $s_0,q,b$ use $b'=B'b\bmod q$. The coefficients of $a,b_1$ are separated, say $\rho(a),\sigma(b_1)$. The column is the sum with weights $\beta(n)\rho(a)\sigma(b_1)$, restricted to $(n,s'r)=1$, of

```math
1_{mn=\mathfrak a\bmod s_0r,\ mn=b'\bmod q}
                  -\frac{1_{(m,s'r)=1}}{\varphi(s'r)}.
```

By the colors, $s_0,q,a,b_1$ are pairwise coprime. The rescaling did not change the comparison's unit condition since all these moduli are coprime to $B'$. Take Cauchy in $m,s_0,q,b$, including the whole choice of auxiliary roots $b$ on the outside. The squared norm of the long and shared weights is at most $MS E_{.05}$ using Preparation, including the truncation on the long coefficient. In the other factor, a sum of absolute squares, insert $\phi(m/M_1)$ from [Spectral](Spectral.md) and extend to all positive $m$. In particular the fixed class and divisibility by $B'$ have been dropped in the square. The count of label choices remains attached to the outside indices. The scale to beat for this sum of squares is

```math
R_* = MN^2/S.
```

In what follows every error is relative to $R_*$. For one separated box before nonzero Poisson terms, all bounded weights, the truncated counts of labels, slots and moduli, the physical length ratios, $F$, and any fixed powers up through $10^{18}$ of $1+v$ together cost less than $E_{.05}$ in each count. This follows from the $E_{.034}, E_{.045}$ bounds and the comparisons in Characters. We show the multipliers explicitly where the scale of the saving matters.

## The mean measure

On opening with column indices 1,2 put

```math
U_i=s'r_i,\quad \Delta=(r_1,r_2),\quad h_0=s'\Delta,\quad
 L=[U_1,U_2]=s'r_1r_2/\Delta.
```

Each term has the short unit tests $(n_i,U_i)=1$. For the comparison times comparison the density of $m$, before multiplication by $M_1\int\phi$, is

```math
\frac{\varphi(L)}{L\varphi(U_1)\varphi(U_2)}
                       =\frac1{L\varphi(h_0)} .                    \tag{10}
```

The absolute rounding error for this tuple is at most $4\tau_2(L)/(\varphi(U_1)\varphi(U_2))$ by inclusion-exclusion. The cutoff has bounded variation at most two, being the product of two monotone transitions between 0 and 1 on disjoint intervals. In a mixed term, say actual on the left, count one reduced class modulo $U_1$ with coprimality against $r_2/\Delta$. The density is

```math
\frac{1}{U_1\varphi(U_2)}
        \frac{\varphi(r_2/\Delta)}{r_2/\Delta}=\frac1{L\varphi(h_0)} .
```

The rounding error is at most $4\tau_2(r_2)/\varphi(U_2)$. With at most $S R^2 N^2$ tuples up to the stated losses, these errors together cost at most $E_{.05}RS/M$, using $d/\varphi(d)\le e(1+\log d)$ for $d\ge1$.

In the actual times actual term there is one class modulo $L$ if and only if
$n_1=n_2\bmod h_0$.
Indeed the classes on all of $s'$ are the same **before** inversion of the short variables, as is the target on the intersection $\Delta$. The mean from the zero frequency is therefore

```math
1_{n_1=n_2\bmod h_0}/L .                      \tag{11}
```

The difference between (11) and (10) has to be averaged with the same short variables and restrictions.

## Discard only what is necessary

We first restrict the actual times actual sum before Poisson. For fixed $m,n_i$ the possible $r_i$ divide the nonzero integer $mn_i-\mathfrak a$. Indeed $mn_i\ge M_1 N_1/2>|\mathfrak a|$ on the extended support. The bounded prime count from Preparation gives at most $E_{.034}$ such divisors with their splittings. This is valid even after the long variable has been extended. The following are three separate estimates.

1. The diagonal $n_1=n_2$ costs at most $E_{.05}S/N$. For each of at most $S$ shared choices up to losses, there are $N$ choices for the common short variable and at most a constant times $M/S$ choices of the long one, before the fixed losses.
2. Off the diagonal, $h_0\le2N_1$. For fixed $\Delta,s_0,q,b,n_1$, there are at most $4N_1/h_0$ choices for $n_2$, and at most $10 M_1/h_0$ for $m$. Both are in one class, the latter by the target at $\Delta$ and the common labels. Thus $\Delta>E_{.07}$ costs at most $2E_{.05}/E_{.07}$, by summing $\Delta^{-2}$.
3. If a prime $p\mid(n_1,n_2)$ it exceeds $z_0=E_{.25}$ by roughness and is coprime to $s'$. Then $ps'\le2N_1$, there are at most $2N_1/p$ choices for $n_1$, at most $4N_1/(ps')$ for $n_2$, and at most $10 M_1/s'$ for $m$. This costs at most $2E_{.05}/E_{.25}$.

For the retained terms apply Poisson in $m$. For (11) we can restore the discarded tuples with the same savings, allowing a factor $10(1+v)$. In detail, at fixed $\Delta$ the number of pairs $r_1,r_2$ is at most $16R^2/\Delta^2$ before splitting. The mean weight $M_1/L$ is at most $5M_1\Delta/(SR^2)$ including the integral. For a diagonal use $O(N_1)$ pairs and sum $1/\Delta$. Off the diagonal use at most $8N_1^2/(s'\Delta)$ pairs. For the common-prime case $p\nmid h_0$ by the unit tests. The latter bound then gains a factor $1/p^2$ by the same count with $p h_0$. For (10) the whole tail $\Delta>E_{.07}$ can be bounded directly by $E_{.05}\sum_{\Delta>E_{.07}}\Delta^{-2}$ without any compatibility test. Thus we may compare (10) and (11) on **all** short pairs for $\Delta\le E_{.07}$.

## Cancellation with the correct modulus

Here $h_0\le4S E_{.07}\le N_1 e^{-3\sqrt v}$. Restore the untruncated short convolution, still in its fixed class, in (10) and (11) only. At fixed moduli the compatible-pair matrix, with unit masks, has operator norm at most $1+2N_1/h_0$ by its row and column sums. For the constant matrix use $2N_1/\varphi(h_0)$. The removed norm in one column is at most $\sqrt{N_1}E_{.045}^{-1}(2+v)^{2^{33}}$ by Preparation. The other column has its ordinary second moment bound, at most $\sqrt{2N_1}(2+v)^{66000}$ for the norm. Thus the cost after the $M_1/L$ factor, shared choices and $r_i$ count is at most

```math
E_{.04}E_{.045}^{-1}\sum_{\Delta\le E_{.07}}1/\Delta^2
```

relative to $R_*$. Here there is no long coefficient left and the remaining combinatorial costs fit $E_{.04}$. This distinction is necessary for restoration.

For fixed $\Delta$ and $r_i'=r_i/\Delta$, impose the short coprimalities with the respective $r_i'$ inside the two short sequences. They are independent of $h_0$. For the other part of the unit tests use $(n_1 n_2,h_0)=1$. At a given $h_0,\Delta$ the decompositions into $s_0,q$, the labels and their supports cost at most $E_{.034}$ by the prime count restriction. Take absolute values of the **difference** of the two short sums after these weights have been pulled outside. Now apply (5) of [Characters](Characters.md) on the scale $N_1$. For the second column there is the additional fixed $r_2'$ mask. In (4) replace its extra divisor $dF$ by $dF r_2'\le x^3$. The loss $\tau_2(r_2')^3\le E_{.034}$ fits well inside the small-conductor margin. Large-conductor norms can only decrease. The fixed class on both columns is retained throughout. In particular the character at the moving primitive conductor does not become principal after the fixed twist.

The difference of short sums, summed over $h_0$, therefore costs at most $N_1^2 e^{-.5v^{.1}}$ before the weights. For each $\Delta$ the $r_i$ count times $M_1/L$ is at most $80 M_1/(S\Delta)$ apart from divisor splittings already counted. Summing this harmonic bound leaves a relative error below $e^{-.4v^{.1}}$. The combination actual times actual minus the two mixed terms plus comparison times comparison thus has zero main term.

All preceding relative errors together fit $e^{-.5v^{.045}}$, including the tail after Poisson by [Spectral](Spectral.md). The [remaining frequencies](OffDiagonal.md) are estimated on the retained actual tuples only. When multiplying back by the long norm one must use the sharper point below for the restoration error.

**Long norm refinement.** Both before and after truncation the long squared norm is at most $2M_1(2+v)^{132000}$ by the ordinary moment of order 16. Scaling by $B'$ is injective. Hence the actual first Cauchy multiplier is at most $MS E_{.04}$, using only truncated *modulus* costs. This absorbs the restoration error after taking the square root.
