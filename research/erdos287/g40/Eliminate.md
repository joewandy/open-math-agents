# Eliminating the local choices without losing a common mass

Work with [the two witnesses](Sparse.md). This is a uniform decision bound in the **value** of $N$, with binary integer arithmetic. It is too large for direct use on the prescribed integers. In particular a bound of order $N/L^{11}$ is still enormous.

## Joint contacts and local masks

Try all subsets $O\subseteq J$ of size at most $\lfloor\epsilon N\rfloor$. Reject adjacent omissions there, omitted endpoints or failure of the ordinary grid test. Impose a one on every endpoint in $T$ and on each site of $T$ touching $O$. For each edge between consecutive sites in $T$ try a bit saying which end will be selected. Both may be selected. Two consecutive sites cannot be on the same row. Collect all the demands at each prime before choosing any mask. This is [the earlier orientation](../notes/orient.md) with an extra mass calculation.

At a prime $p$, list all subsets $C$ of the available cofactors containing all demanded ones, with $p\mid\sum_{j\in C} B/j$. Form the polynomial with **nonnegative** coefficients

```math
F_p(X)=\sum_C X^{(\sum_{j\in C} B/j)/p}.
```

A row with no allowed choice gives the zero polynomial. For the product $F=\prod F_p$, compute just the support, retaining the Boolean value of each coefficient after each multiplication. A present exponent $b$ means that there is one joint selection with $BR(Y)=b$. All path obligations already hold for every such selection. Conversely every word passing the arithmetic test occurs in at least one orientation, by choosing a selected end on every contact. Repeated demands for a single site appear only once in its mass. The polynomial product is not a count of distinct words over the different orientations.

For a direct witness test whether $B(1-R(J\setminus O))$ is a nonnegative integer on the support. For repair require a present exponent at least $B(1+\epsilon-R(J))$. Checking the maximum suffices only in the latter case. The tests are exact rational comparisons. Back substitution recovers the selected row masks. A repair witness still needs the stated paper lift for the existential conclusion. The omitted pair in a proof by rejection can depend on all bits of the original list.

## Bounding the search

* Write $h=\lfloor\epsilon N\rfloor$. The number of ordinary trials is at most $(h+1)N^h$. Its logarithm is $O(N/L^{10})$. Even recording each omitted integer explicitly suffices.
* Let $E$ count internal edges in $T$. The [two-form calculation](../g23/defect/contacts.md#two-elementary-bounds) with the [larger range check](../g23/abundance/supports.md#counting-losses-under-dilation) gives $E\le40(1+20\ell)^2 N/L^2$. Indeed write the increasing consecutive integers as $ap,bq$ with $a,b<A$ and large prime factors $p,q>N/A$. They are unique. Only the sign $bq-ap=1$ is needed. For each fixed $a,b$ the bound is $10N(a/\varphi(a))(b/\varphi(b))/(abL^2)$. The sieve remainder after normalization is bounded by $L^{44}\exp(-.06 L)<.01$. Sum using $\sum_{a\le A}1/\varphi(a)\le2(1+\log A)$. Thus at most $2^E$ orientation trials suffice. Traversing the entire cap just to find contacts is permitted by this time bound.
* A local catalogue has at most $2^A$ masks. All exponents in a product are at most $3B$ since the mass of the full interval is below 3. Even using $B\le A!$, a product by direct Boolean convolution has time $\exp(O(A\log A))$ per row, allowing polynomial overhead in $N$. This also covers isolated rows. They cannot be dropped from an exact mass test. The contribution is negligible on the global exponent scale because $A<L^{20}$. No enumeration of the product of all row catalogues is charged as a single operation.
* There are at most $N$ trials for the start and at most $N$ rows for each. Finding primes through $N$ and membership in the sets can use trial division and integer comparisons, including a power comparison for the floor of $N^{.501}$. All ordinary subset sums can be calculated with denominators dividing $N!$. The integer bit cost outside the displayed searches and polynomial supports is polynomial in $N$. One can apply the algorithm on the stated domain without testing an irrational boundary by a fractional comparison to $N$.

This gives $\exp(O(N\ell^2/L^2))$ time in total. Nothing in this argument says that the contacts are independent, that the number of orientations is small at an assigned maximum, or that the product support fills an interval. The new bound compares to enumeration of all site bits or all short-row masks together. It is not a lower bound or a claim of optimality.

## Additional elimination on the direct side

Here is a useful check on the role of the sparse set. Let $D_0=\operatorname{lcm}(1,\ldots,A)$, equal to $B$. A direct witness needs $D_0 R(J\setminus O)$ integral, a much stronger test than the repair grid. At every prime $r>A$ the full contribution of the remaining ordinary sites with $r\mid n$ must be integral at $r$. Every such row which fails when all its ordinary sites are selected needs at least one ordinary omission. If these rows have disjoint sites, their number is a lower bound on $|O|$. The same statement holds for the successive missing prime powers of $D_0$ with the correct required digit. This check can reject whole patterns before any convolution, but its sign at the two assignments is not known.
