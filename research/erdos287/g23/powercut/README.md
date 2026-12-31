# Polynomial positivity after compression

This package proves a finite spectral transfer and applies it to the signed
subset operators in [the product argument](../labels/products.md). Its only
Lean dependency outside this folder is Mathlib. The namespace is
`Gap287.G23.PowerCut`.

## What the compression preserves

Let $T$ be symmetric on a real inner product space, and let $K$
contain $u,Tu,\ldots,T^d u$. This condition is `Through K T u d`.
For an orthogonal projection $P$ onto $K$, set $A=PT|_K$.
`Through.polynomial_eq` preserves the vector $r(T)u$ through degree
$d$. `Through.form_eq` proves the stronger scalar identity

```math
\langle u,r(T)u\rangle=\langle u,r(A)u\rangle
  \qquad(\deg r\le 2d+1).
```

For a positive power write its exponent as $i+1+j$ with $i,j\le d$.
Move the first $i$ powers to the left argument. Both resulting vectors
lie in $K$, so projecting the middle application of $T$ preserves
their pairing. `Through.mixed_form_eq` also allows two vectors with
different power limits.

`Through.interval_rule` assumes just the two quadratic bounds
$a\|y\|^2\le\langle y,Ty\rangle\le b\|y\|^2$ for $y\in K$.
It constructs at most $d+1$ nodes in $[a,b]$ and nonnegative weights
of total mass $\|u\|^2$, reproducing every such polynomial form. The
finite spectral theorem is used only on the span of these $d+1$ powers.
Neither the ambient space nor the supplied subspace needs to be finite
dimensional for this result.

For positive $T$, `projected_polynomial` accepts the quadratic bound
on $PTP$, and `projected_norm` accepts its operator norm bound.
Nonnegativity of the polynomial on $[0,b]$ gives a nonnegative form.
`Through.falling_lower` also transfers a nonzero scalar lower bound.

## Commuting projections

For commuting elements $E_i$ of any real algebra with
$E_i^2=\rho E_i$, put $T=\sum_{i\in S}E_i$.
`Scaled.factorial_operator` proves

```math
\prod_{v=0}^{l-1}(T-v\rho\,1)
    =l!\sum_{\substack{I\subseteq S\\|I|=l}}\prod_{i\in I}E_i .
```

In the induction, the $l$ repeated indices contribute $l\rho$
times each product. Inserting an absent index counts every larger
subset $l+1$ times. `Scaled.atom_identity` then identifies the full
signed sum in equation (2) with the polynomial for any natural capacity
$L$, with $a_j=(L)_{\underline{j}}/L^j$. All terms vanish for
$j>L$. `falling_eval` gives the scalar binomial sum explicitly.

For $E_i=\rho Q_i$ with commuting orthogonal projections $Q_i$,
`Scaled.atom_form` gives the bilinear identity before restriction.
`Scaled.compressed_positive` proves positivity after compression by
$U^*(\cdot)U$, assuming nonnegative $\rho,\tau$ and the following
inputs.

* A nested sequence of subspaces $W_n$ starts with the image of $U$.
  Each $Q_i$ for $i\in F$ maps $W_n$ into $W_{n+1}$.
* On $W_{L-1}$, the total $\sum_{i\in F}\rho\|Q_i y\|^2$ is at
  most $b\|y\|^2$. For $L=0$, natural subtraction gives $W_0$.
* Every scalar polynomial `falling (L*τ) ρ m` for $m\le L$ is
  nonnegative throughout $[0,b]$.

For $j<L$, the proof uses $d=\lfloor(L-j)/2\rfloor$, hence
$j+d\le L-1$. At $j\ge L$ the polynomial is constant. The package
leaves the scalar estimate and the analytic construction of the
projections, subspaces and marginal bound to the application. It proves
no prime estimate or conclusion about Erdős 287.
