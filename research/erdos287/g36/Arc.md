# Testing all positions in the eleven-group sample

G23 already explored coefficients for individual Fourier modes. Here we check integer counts and the conditional means and second moments of the additional scores jointly. Can they force a useful distance when the total expected count is only 28, a benchmark near the third logarithm 6000 with the G35 support? This is a stopping test for one approach. There is no prime sequence or reciprocal sum in the model.

Work on the circle of 11 groups with counts $C_i$. If no hit pair has distance 3 through 8, all occupied groups fit in three consecutive positions. Indeed, move a nonempty position to zero. All others are in $-2,-1,1,2$, and even the largest separation between representatives in $[-2,2]$ must be at most two.

Normalize the ideal $P^2$ law to probability. Set $T=28,\ t=T/11,\ L=.24,\ H=.48$. For one added long coordinate per group test

```math
\mathbb E C_i=t,\qquad
 \mathbb E(C_i C_j-\mathbf 1_{i=j} C_i)\le R t^2,\qquad
 \operatorname{Cov}(C)\succeq Ht\, I .                              \tag{1}
```

The last inequality tests every mode simultaneously. It follows in the ideal comparison by projecting each centered group count onto the long-coordinate scores. Now add the observations $Y$ of the first $L$ of those coordinates, with their ideal second moments **on every one-hit restriction**:

```math
\mathbb E Y=0,\quad \mathbb E YY^t=Lt\,I,\qquad
 t^{-1}\mathbb E C_iY=L e_i,\qquad
 t^{-1}\mathbb E C_i YY^t=Lt\,I+L^2 e_i e_i^t .                 \tag{2}
```

These are independent-coordinate predictions. A hit adds the evaluated length to that group's mean. Matching each unmarked coordinate contributes length times the group mean on the diagonal. In an actual one-prime calculation the two extra lengths here would cost .48 in addition to .019. We grant the ideal identities to the test. We do not divide by a score at its zeros or assert exact estimates for primes.

The longer unconditioned projection and (2) are compatible. From (1) and (2) the covariance of $C-Y$ is at least $(H-L)t I$, and $Y$ is orthogonal to its centered version. A vector with covariance $(H-L)t I$ and this same cross covariance with $C$, orthogonal to $Y$, can thus be obtained by linear projection onto centered $C-Y$ plus independent noise. This gives the full $H$ projections, with the short part shared.

The first screen fits counts, allowing every integer triple of the form $(a,b,a)$ through a cutoff. At 28 it returned a cost about 3.3423 on that search. We only need a feasible law. Take the following triples with probabilities $1/8,3/8,3/8,1/8$ respectively and rotate uniformly:

```math
(8,8,8),\quad(9,6,9),\quad(11,10,11),\quad(10,12,10).
```

The other eight positions are empty. This has all of (1) at $R=759/224<3.39$. The joint test (2) is feasible too. Specify the moments of $(1,Y)$ by a positive matrix on each pattern before rotation. With leading entry one the Schur complement is the covariance. Independent centered variables of variance one can be linearly transformed to have any such covariance. Rotate the spatial entries with the pattern.

The search alternated positive and linear constraints. The first exploratory rotation used the wrong index for the constant and overflowed. The corrected version fixes that index. The rational check uses the rounded seed entries from arc.txt, enforces the equations by exact row reduction in each rotation orbit and symmetrizes. It checks every equality, positive definiteness by rational elimination, all 44 count patterns, their maximum pair price and the full covariance lower bound directly. The rounded values alone are not the certificate.

These observations alone cannot distinguish a useful distance at this benchmark and the G35 price. Stop the first projection and its conditional redesign. No obstruction for all scores or all parameter values follows.
