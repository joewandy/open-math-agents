# Test at an unrestricted maximum

The [assigned family](Theorem.md) is settled by the short last row and the location of the omitted pair. What would force a gap when the last row does not restrict the first term?

## The original list

If the first term is at most $.244M$ the proof already works. At later starts, a near crossing is still impossible in a gap-free list. The joint projection leaves three patterns. This is a genuine difference between starts. For instance every sufficiently large $42\cdot 30^r$ divides the least common multiple through its square root, since its maximal prime powers $2^{r+1},3^{r+1},5^r,7$ are eventually below that root by $5^2<30$. By [G28, equation (1)](../g28/Optimal.md), there are exact lists with this maximum starting at or above $.36M$. The example only tests the proposed implication from exactness to an early entry.

An attempt to transfer failure to a smaller maximum by truncation also needs a new premise. Keeping a proper initial segment loses positive mass. At first entry $A$, a replacement sum supported on $[A,U]$ for $U\le1.9M/3$ has mass at most $\log(U/(A-1))<1$ already for $A>.244M$ at this scale. Restoring the mass below $A$ introduces new coverage constraints. In particular when a step-four crossing puts a pair at $z,z+1$, any new start at or below $z$ with both endpoints of the pair below the new maximum would force a gap. No inference to a second failing cap follows by this procedure.

For a far pair itself, a second pair within $[2,M]$ from those **same two primes** is impossible. For a fixed orientation the lower site is unique modulo $pq$ by the two congruences. The reversed orientation gives a lower site congruent to $-1-z$ modulo $pq$. Here $p,q>X>M^{.9}$, so $pq>2M+1$. The second solution is outside the interval in either orientation. A lift to a later obstruction needs different information.

## The signed prime data

The first test is to keep every prime bit and the projected products together. Do these data force a near crossing? Even giving a hypothetical stronger same-group price of 3.425 to all these scores would leave the five-group comparison consistent with no near crossing. The actual spectral proof in [G23](../g23/weighted/README.md) only has its own ranges, weights and onset.

In the abstract model make the available groups $\{2\},\{0,3\},\{1,4\},\{0,4\}$ with probabilities $.3,.3,.3,.1$ respectively. In the second and third sets keep respectively 0 and 4 only with probability $2/3$. This gives every group the same availability $\tau=.3$, and every far pair has positive probability of being available together. No near pair can be available. Use the [G23 product construction](../g23/labels/products.md) in its first regime with $R=1/\tau=10/3$. It uses only these common probabilities, the exclusion and the size inequalities verified below. This tests all the surviving cases jointly.

**Redesign.** Let each signed score spend a different length budget, using a longer mixed projection wherever distribution permits. Also allow any number of labels and any positions. A putative unrestricted gap argument has to distinguish the following model for the classical data. Normalize distances to $[1,3]$, covering the necessary range through $e$ with room for endpoint errors. On the circle of length 4 take all labels in a random half-open unit arc as the available set. Then $\tau=1/4,\ R=4$. No contact is possible. The affine transport also preserves a shared label through invertible affine changes.

Here are details for the varying budgets. Use the continuous reference inner products of the divisor calculation. They contain no assumption about a realizable prime sequence. Put $r=1/4,\ V=L^2([0,r]^k)$. For each variable let $D_i$ integrate out its coordinate. The short-space operator $E_i=D_i^*D_i$ is $r$ times an orthogonal projection. The operators commute. Conditional on availability $S$, take the positive operator

```math
\prod_{i\in J} R E_i \prod_{i\in S\setminus J}(1-R E_i)
                    \qquad (J\subseteq S).
```

Their sum is the identity since $Rr\le1$ and the products expand. Equivalently, on the atom $J$ of a uniform random subset of $S$, compose its square root scaled by $2^{|S|/2}$ with a centered Gaussian isometry into $L^2$. This yields a common isometry $Z_0$ on $V$ with actual bits $I_i=1_{i\in J}$. For any tested subset $A$, the inner product with multiplier $\prod_{i\in A} I_i$ is the integrated marginal inner product times

```math
R^{|A|}\Pr(A\subseteq S)\le R^{|A|-1}
                     \quad(A\ne\varnothing).
```

It is zero on a forbidden pair. At one mark it is exact. These statements follow by summing the operators over all $J\supseteq A$. In particular $I_iZ_0(f)=P_i(D_i f)$ with $P_i$ an isometry since the squared norm is $\|D_i f\|^2$. Every function on the remaining box is such a marginal.

Allow arbitrary marked functions $F_i$ whose remaining coordinates are at most $d\le r$, and let $\lambda=1/2-d$. Write $P=\sum_i P_iF_i,\ T_\lambda F=\sum_i 1_{t_i\le\lambda} F_i(t_{-i})$, extending by zero in the other variables. Put $D=\sum_i\|F_i\|^2$ and $X$ equal to the sum of ordered distinct-label inner products of the lifted terms of $T_d F$. Using the displayed joint law and Jensen on the sum of lifts within $S$, as in [G23](../g23/labels/model.md), gives

```math
\|P\|^2\ge (1-Rd)D+R\tau(dD+X)
          =(1-(R-1)d)D+X\ge\lambda D+X=\|T_\lambda F\|^2.
```

The last inequality uses $R\le4,\ d\le1/4$. On $V$ the mixed products with $P$ agree with those of the lift. Hence the map
$Z_0(f)+P\mapsto f+T_\lambda F$
is a contraction on the indicated span for **each** $d$.

The simultaneous assertion is important. Include $r$ and order any finite list of budgets from large to small. The spans on the probability side shrink, and the required projection boxes increase. Begin with the contraction at $r$. Given a contraction $C$ on the whole original span with the previous projections, the next prescribed component $B$ orthogonal to the old box satisfies

```math
\|Bx\|^2\le\|x\|^2-\|Cx\|^2
```

on the smaller span. Indeed on that span the old projection agrees, since the longer lift restricts to the shorter lift. Define the contraction $(1-C^*C)^{1/2}x\mapsto Bx$ there, extend by continuity and zero on the orthogonal complement, and apply it to $(1-C^*C)^{1/2}$ on the whole span. Append this component to $C$. Induction gives a **single** contraction satisfying all the mixed products at once. All spans here may be closed. As in G23, the adjoint plus independent noise of covariance $1-CC^*$ gives a common isometry $Z$ on the largest projection box, agreeing with $Z_0$ on the short box. The construction needs no limiting argument for any finite score test.

Thus linear combinations cannot use incompatible gains from different cutoffs to infer a contact. The reference square for a fresh test at the second label also charges at least $1/v\ge4$ for evaluating it at a prime when its remaining length is $v\le1/4$. This follows by Cauchy on that coordinate. In G34 its actual reference price at fixed remaining configuration is $1/(a-s)$. The model's two-mark multiplier is at most $R\le4$ on each such marginal and thus respects those upper bounds. The model allows the small errors for the ideal contractions used in the signed comparison.

This test addresses only the stated inner products, zero-one multipliers and upper inequalities. It does not identify products of arbitrary divisor polynomials pointwise, model all relations between different sample integers, or supply an integer counterexample. The construction does not model a price of 3.425 at arbitrary positions for these larger supports. A general proof needs arithmetic beyond the data just tested. The [G23 converse](../g23/exact/README.md) also concerns absence of a much broader class of adjacent prime powers. None of the three projected patterns proves that absence.
