# What can go wrong with doubling?

[Overview](../README.md) · [Conditional induction](../lean/DoubleLink.lean#L128-L170) · [Obstruction](../lean/StallInfinite.lean#L36-L54)

A proof through $Y$ gives a starting interval. We would like to extend it through $2Y$, then $4Y$, and keep going. What would guarantee the next step?

## A sufficient condition for a step

At $Y\ge 2^{1800}$, the finite search in [DoubleLink](../lean/DoubleLink.lean) uses primes $p,q$ and neighbouring multipliers $a,b$ with size and congruence restrictions. It sets

$$
q=1+a\frac{p^2-1}{b}.
$$

Under those restrictions the quotient is integral and $|ap^2-bq|=1$. The proof [`one`](../lean/DoubleLink.lean#L141) uses a successful pair to cover every maximum in $(Y,2Y]$. The [iteration theorem](../lean/DoubleLink.lean#L147) propagates that coverage. [`universal`](../lean/DoubleLink.lean#L165) assumes a success at every required doubling.

## A proved obstruction to a fixed rule

Fix $A>0$ and nonnegative integers $K,G,B$. [`infinite_no_powers`](../lean/StallInfinite.lean#L36) proves that infinitely many primes $p>B$ with $p\equiv1\pmod A$ have the following property. For every $1\le a,b\le K$ and $1\le g\le G$, any integer $q$ satisfying

$$
|ap^g-bq|=1
$$

has absolute value different from every prime power. In particular, restricting attention to the prime square and any fixed finite list of multipliers can leave a chosen prime with no suitable neighbour.

The construction [imposes congruences](../lean/StallProgression.lean) that force extra prime divisors and then uses primes in an arithmetic progression. The result allows many starting primes to be bad. It does **not** say that all candidates at one scale fail. A search that changes the starting prime or allows growing multipliers is still possible.

A useful next theorem would have to supply a successful candidate among the permitted choices at each scale, or provide a different way to cover the interval.
