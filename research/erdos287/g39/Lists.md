# Keeping all the constraints on one list

For a list $A$ and a pair starting at $z$, let $R(A,z)$ say that both sites are in the span of $A$ and neither belongs to $A$. A gap is equivalent to $\exists z\, R(A,z)$ for each $A$. In a list ending at 8 and starting at 2 the choices $\{2,5,6,7,8\}$ and $\{2,3,4,5,8\}$ need different pairs. Their only choices are 3 and 6. This is a test of logical direction. The sets are not exact sums.

## How far the mass argument can go

Write $m=3181^r$ and consider the suffix $[3m,10m]$. Its first site is compulsory. The highest 3181 row selects $3,4,5,7,8,9,10$ times $m$, and omits $6m$. Allow further compulsory zero and one bits, including these bits in the two totals. If the zero set has an adjacent pair or intersects the one set there is an immediate contradiction. Otherwise assume the total number of fixed sites is at most $m/10$.

There is a fractional solution on this suffix with both endpoints, all fixed bits, all path inequalities and **exactly** unit reciprocal mass. To see this, first take every site outside the prescribed zeros. This covers the path and has mass at least
$\log(10/3)-1/30>1$.
For a second cover use all odd sites except prescribed zeros, add the prescribed ones, and insert both neighbors of every removed odd site. These neighbors exist because the endpoints are selected and they are not prescribed zeros. Every edge of the path has an odd endpoint, so this is a cover. Its mass is at most

```math
1/(3m)+\tfrac12\log(10/3)+2(m/10)/(3m)<1.
```

Take a convex combination of the two membership vectors to obtain mass one. This proof keeps the endpoints and the individual prescribed bits. It also preserves any constraints expressed entirely by their already compatible values. The blend need not be integral, and no new prime rows are assumed to hold. In particular this construction does not solve the original problem.

The independent redesign considered the actual row constraints as complete allowed tables, as in the cap 12 test, instead of treating compulsory bits as all the information. When row choices are retained, checking the extension of a cover at the prescribed cap is again an exact joint feasibility question. [G23](../g23/exact/README.md) gives an alternative for a related span with either a nearby prime-power pair or many counterexamples ending at one of two possible endpoints. It does not supply the missing choice at this particular endpoint. [G31](../g31/Exact.md) preserves an optimum whose sign is unknown. No scalable extension obstruction with the needed inequality has been found here. End this route at that point. The positive route below must supply an actual adjacency, not a density of prohibited sites.
