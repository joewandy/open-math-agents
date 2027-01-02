# Conditional moments of two labels

Use $Y_0=X^{10^{-8}}$, omitting the reserved prime. This is the two-coordinate version of the calculation for one label.

Condition on the two disjoint sets of primes in $(Z,Y_0]$ hitting either label, of total size $s$. The bound (2) of [Complete](prior/Complete.md) with two removed coordinates gives
$$
 E(P^2\mid\text{the two sets})\le1.00001\cdot 9^s J^4 I^{k-2}.
$$
At a forced prime a row still costs at most $2+(k-1)/p\le3$ including absence. The two removed coordinates cost $J^2$ per row. At an unforced prime the absolute mean of any other local function is $2/(p(p-2))$ and the cross second moment for distinct remaining labels has magnitude $(p+2)/(p^2(p-2))$. The Gram row sums are bounded by $1+4k/p^2$ at the constant and $(1+8k/p)/p$ at an active coordinate, giving the same product estimate with $12k^2/(Z-1)$ in the exponential.

See [the marked-product bound](../../method/Many.md) for its use on the actual progression and [the transfer calculation](../../reserve/Removal.md) for the effect of the omitted prime.
