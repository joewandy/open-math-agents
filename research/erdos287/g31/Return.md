# A rational target in the sparse return

This note isolates a second route from prime rows to actual lists. It uses the earlier **paper proofs** identified below. [Precision](Precision.md) has a different, direct proof that does not rely on this route. This one gives an exact optimization, including at a prescribed rational mass, for a different set of inputs.

Use $I=[m,N]\cap\mathbb Z,\ .15N\le m\le .35N,\ L=\log N,\ \ell=\log L$, for $N$ sufficiently large. Fix $A\ge1$. Let

```math
P_0=\operatorname{lcm}(1,\ldots,\lfloor N^{.58}\rfloor),
 \qquad K_p=N/p,\qquad K_0=L\ell^2 .
```

Use the [version without the entropy step](../notes/sparse.md#choosing-the-other-rows) of the earlier sparse system, with saving exponent $A+8$. Write $\mathcal H$ for the rows retained there, restricted to $I$, and $H$ for their union. These are **entire** rows, disjoint on sites, with one row per retained base. They include

1. **all** rows $pj$ with $p\le N$ prime and $K_p<K_0$, called short here,
2. additional prime rows and rows of multiples of the first power outside $P_0$ for bases with this power of exponent at least two, of total size $O_A(N/L^{A+8})$.

The full interval $[1,N]$ may be used to count the sizes. The total size of $H$ is $O(N\ell/L)$, by prime counting summed over the short cofactors. A site outside all rows with a residual prime either divides $P_0$ or lies on an unretained ordinary prime row. Only the former possibility remains after the latter rows are treated. For a row $r$, write $R_r=\sum_{i\in r}x_i/i$.

## Statement of the return

Let $y$ be **any** rational in $[.99,1.01]$ whose reduced denominator divides the product of short primes. Give actual masks on $\mathcal H$, selecting any endpoints there. Test

```math
P_0\left(\sum_{r\in\mathcal H}R_r-y\right)
                                \in\mathbb Z .                       \tag{R}
```

At a short prime this is $\sum x_{pj}/j\equiv py\bmod p$, since $py$ is integral there. At every other row this is $P_0R_r\in\mathbb Z$. Indeed the residual prime powers are pairwise coprime, and the contribution involving $y$ has no other residual prime. Thus these row tests together are equivalent to (R).

There is a list with **both endpoints**, mass **exactly $y$**, with every short bit unchanged and no missed pair except possibly those already missed on $H$. Conversely the restriction of any such list of mass $y$ passes (R). Consequently minimizing any increasing function of the set of missed pairs gives the **same minimum** on the passing masks as on the actual lists. An increasing function here allows equality when misses are added. One can fix an arbitrary joint restriction on the short bits. One can also require a specified set of pairs to be met. An infeasible minimum is $+\infty$. Additional retained rows may change during the return. No preservation of their individual bits is needed for either inequality.

## Exactly what is used from the earlier construction

The following gives the changes to the proofs, to avoid assuming that an existence theorem for one integer target allows an arbitrary rational target.

* Use the selection of rows and the [simultaneous supply for all the ordinary rows outside the system](../notes/sparse.md#omitting-sites-on-the-remaining-rows). This is a paper input about available positions, independent of the target. Starting with the specified masks and all other sites selected, delete only at those available positions. This makes $P_0R_r$ integral on each excluded row, without introducing misses or touching endpoints or $H$. The supply proof handles the shorter excluded rows by even cofactors and the long ones by a joint separation and residue argument. We now have a set $S$ with

```math
P_0(R(S)-y)\in\mathbb Z .
```

  In particular the number of defects is $O(N\ell/L)=o(\tau N)$, for $\tau=L^{-1/20}$. In the reverse direction one tests each retained base separately in a true equality. No site outside its row has an uncancelled power at that base after multiplication by $P_0$.

* Use the [positive-cost modification](../notes/sparse.md#restoring-exact-mass-without-a-new-pair-of-omissions) of the [.58 adaptive return](../notes/adaptive.md). Its inputs to the denominator construction are the current sites and holes, the interval and the bound $o(\tau N)$ on old defects. Put both holes in each old defect among the discarded holes before pruning. These steps do not use the value of the mass target. We use the proved supply and resolution conclusions there as paper inputs. They give an initial grid $Q'$, sampled separated centres and central reserve, and a chain of least common multiples with final member $D'$ divisible by $P_0$. In this notation $Q'$ is unrelated to the fixed even grid of [Grid](Grid.md). In applying the directed sampling step with $\rho=L^{-1/16}$, the actual retention probability at an interior directed candidate is $(3/4-\rho)^2/4$, eventually at least $1/8$. Taking half the expected count on the largest class modulo three therefore retains at least a fraction $1/48$ when needed, including for the original directed thresholds. This uses the same positive-proportion argument and the same two sets of sampled positions.

* **Effect on short bits.** All prime powers used to form $Q'$ are at most $N\exp(-3L^{9/10})$, by the stated pruning. Each [subsequent enlargement](../notes/directed.md#choosing-the-corrections) uses a power $q$ with $N/q\ge N^{.008}$. Thus every prime power in $D'$ is at most $\max(N\exp(-3L^{9/10}),N^{.992})<N/K_0$ eventually. A recorded centre $qj$ divides the enlarged denominator, because $j$ divides the old denominator and the base of $q$ does not divide $j$. A neighbour that has to be filled divides the old denominator. The final fillings, coarse deletions and central changes all divide $Q'$. It follows that **every site changed after $S$ divides $D'$**. No multiple of a short prime can change. This argument gives no such protection for every member of $H$.

* **Effect of the target.** Start the [reverse steps](../notes/directed.md#why-the-reverse-steps-preserve-the-gaps) with the integer $D'(R(S)-y)$. At an enlargement $D_0\to D_1$, choose signed inverse sums of the recorded cofactors to cancel the current cleared difference modulo $D_1/D_0$. Fills of required neighbours contribute zero modulo that ratio. The numerator to be cancelled is arbitrary in the cited proof. This gives $D_0(R(S')-y)$ integral at the next step, regardless of whether $D_0y$ is integral. In particular it would be wrong to demand $P_0 y\in\mathbb Z$ at the outset. No new defect is created. At the end the excess lies on the $1/Q'$ grid.

* **Real margins.** [After filling holes dividing the grid](../notes/adaptive.md#restoring-the-exact-target), the resulting excess over $y$ is
  $\log(N/m)-y+o(\tau)$. This exceeds the entire central reserve mass, which is $o(1)$, because $\log(1/.35)-1.01>.039$. The eligible coarse deletions have mass at least $\frac12\log(N/m)-o(\tau)$, which exceeds the excess by at least $.99-\frac12\log(1/.15)-o(1)>.04$ eventually. Thus stop within the middle third of the reserve mass on the grid, as each step costs at most $10/N$ and the reserve has mass of order $L^{-1/16}$. The central grid supplies the exact residual deletion. The same separation argument keeps both endpoints and creates no new defect.

Projection of an actual list to $H$ can only remove counted misses. Extension from $H$ can only remove counted misses as well, in the opposite comparison. Together these imply the asserted optimization and feasibility equalities. In particular, with the *number* of misses as cost, an optimal mask returns with exactly its set of misses. This is not guaranteed for a nonoptimal mask.
