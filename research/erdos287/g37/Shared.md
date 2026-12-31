# Coupled test at the length of the union

Here is the check that stops the proposed redesign. Instead of squaring a short row, use vector coefficients $v_d$ on rows of **full** length $\theta=.019$. Require their inner product to vanish only when the union of the two rows' prime supports has logarithmic length greater than $\theta$. This allows each row to be long and to share whole sets of primes with other rows, including at different labels. A squared norm of the vector sum is nonnegative. The test below concerns the ideal G35 single-hit calculation. There is no new prime estimate or excluded maximum in it.

A row $d$ consists of $k$ positive integers $d_i$, each of length $u_i=\log d_i/V\le Y=10^{-13}$, with squarefree product coprime to the wheel through $Z=2^{k^{3/2}}$. Allow only rows with $\sum u_i\le\theta$. Use $k=11\cdot2^{4050}$, $w=\prod_{p\le Z}(1-1/p)$ and the scale in the plan. Absorb reciprocal square roots in the coefficients, extend them by zero and normalize $\sum_d\|v_d\|^2=1$. The ideal rate under the harmonic matching rule is

```math
T=\sum_i\sum_{d_{-i}}\left\|\sum_m\frac{v_{d_{-i},m}}{\sqrt{wVm}}\right\|^2.
```

Here the notation inserts $m$ at $i$. This trial can beat the old comparison only if $T>36.5$ at the given joint price and diagonal allowance.

Divide $[0,Y]$ into $k^2$ equal bins of length $\Delta=Y/k^2$, assigning endpoints once. Use $x_b$ for the lower end of bin $b$. On the one-variable space of squarefree numbers coprime to the wheel let $P_b$ be the projection onto the unit vector proportional to $1/\sqrt m$ in bin $b$, zero outside it. Write $h_b=\sum_{m\in b}1/(wVm)$ on this support. Then $h_b=\Delta(1+O(k^{-10}))$ with error below $\Delta k^{-9}$. For the comparison one can use [the harmonic estimate](../g36/Estimates.md) directly. The coprime sum differs from its linear approximation by at most $(1+\log W_{\rm wheel})^2$ at each endpoint, the square-factor loss divided by $wV$ is at most $2/Z$, and $\log W_{\rm wheel}\le Z\log Z\ll V^{.001}$. Also $1/w\le(1+\log Z)^4$, using $\sum_{p\le Z}1/p\le3\log(1+\log Z)$ and the convergent higher powers.

Measure all bin indices and within each bin split orthogonally into its projection $P_b$ and its complement. Use squared norms of these tensor components of $v$ as probabilities. Put $L=\sum_i x_{b_i}$ and $F=\sum_{i\ \mathrm{projected}}x_{b_i}$. Then $F\le L\le\theta$. We claim

```math
\Pr(L+F>\theta)<10^{-9}.
```

Fix all bins and a proposed projected subset $S$. Dropping the complementary projections on the other coordinates only increases the mass. Fix the remaining unprojected indices. Projection on $S$ now has squared norm

```math
\sum_{d,e}\sqrt{\alpha_d\alpha_e}\,\langle v_d,v_e\rangle
```

where $\alpha$ is the product probability from squared unit vectors on $S$. If $L+F>\theta$, a nonzero summand requires some prime shared between the two draws on $S$. Otherwise the fixed indices are disjoint from both draws on every valid row, and the union costs at least $L+F$. At a given prime $p>Z$ each draw coordinate has divisibility probability at most $3/(pw\Delta)$ by the ordinary harmonic sum. A union bound over all label pairs and primes gives probability at most $9k^2/(Zw^2\Delta^2)$ of any such sharing. Cauchy's inequality on the ordered draws thus bounds the displayed norm by

```math
\frac{3k}{\sqrt Z\,w\Delta}\sum_d\|v_d\|^2.
```

Sum over fixed indices and bin choices, which partition the original mass for fixed $S$, then over the $2^k$ subsets. The result is below $10^{-9}$ since $\sqrt Z=2^{k^{3/2}/2}$ and $1/w<k^8$. Consequently $\mathbb EF\le\theta/2+10^{-9}$.

Finally, for $\eta=\theta/(1000k)$ Cauchy's inequality on the bin contributions to each coordinate gives

```math
T\le\left(\sum_b\frac{h_b}{x_b+\eta}\right)(\mathbb EF+k\eta).
```

The first factor is at most $(1+k^{-9})(\log(1+Y/\eta)+\Delta/\eta)<2821$ by the integral test. Thus $T<27$ by the rational check. This test keeps the actual union before any matching. It even allows the reciprocal factors on different labels to overlap between the two rows.

Stop this construction. The argument concerns orthogonal coefficients on individual pairs of rows. It does not cover arbitrary positive polynomials whose high terms cancel only after adding several entries, nor does it force the actual prime-pair price. A small gain on a finite table, without a scalable construction and both moment estimates, is insufficient.
