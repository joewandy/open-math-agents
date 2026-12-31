# Testing one digit and keeping track of every gap

This is a paper argument for review about a **single common set** in the original Erdős 287 problem. It gives an exact reciprocal sum under a weaker arithmetic test if we permit some specified pairs to be missed. It also gives a necessary condition for failure of the transfer **without** any such permission. Neither the existence of the weaker input nor the removal of all the exceptional gaps is proved here.

Let $N,m,b$ be positive integers with

```math
L=\log N\ge10^{18},\qquad .99N\le b\le N,\qquad
 .99\le h=\log(b/m)\le2.01 .
```

In particular $.13N<m<.372N$. A word selects both ends of $I=[m,b]\cap\mathbb Z$ and meets every adjacent pair. Write $R$ for the sum of reciprocals of the selected sites. Use $C=\operatorname{lcm}(1,\ldots,N)$, the fixed cubic multiplier $D$, $a_p=v_p(C)$ and $E_p=v_p(D)$.

A prime is active when $k_p=E_p+1\le a_p$. Its row consists of the multiples of $p^{k_p}$ in $I$. The full test asks for $p^{a_p-E_p}\mid CR$ at each active prime. This is equivalent to $DR$ integral. Every active power exceeds $N^{.667}$. Thus the rows are disjoint, all off-row sites divide $D$, and each test depends only on the bits on its own row. Call a row ordinary, square or high according as $k_p=1,2$ or $k_p\ge3$. Every test with at least two digits is high. Write **one-digit test** for the following weaker rule.

* At active primes $p\ge10^9$ require just $p\mid CR$.
* At smaller active primes keep the full test.

An exact level $p^f$ consists of the sites $n$ with $v_p(n)=f$. The **relaxed lower levels** are those with $p\ge10^9$ and $k_p\le f<a_p$. The relaxed multiplier has exponent $a_p-1$ at these bases, and $E_p$ elsewhere. Its integrality test is precisely the one-digit rule.

A short prime has $N/p<\lfloor\log_2 N\rfloor^{19}$. These are ordinary rows.

## How this changes the test for the original problem

The neighbourhood projection proves a conclusion about **genuine words without exceptions**. All active choices within $N^{.16}$ integer places of every high site, and whole ordinary rows reached through products of row lengths up to $N^{.10}$, can be prescribed jointly on the way from $DR$ integral to mass one. This uses the full test. Restoring the lower digits remains the issue if we start with just the weaker test.

In the central span $1.04\le h\le1.92$ the following **existence** questions are equivalent, even fixing the same short pattern.

1. Does a word pass the one-digit test?
2. Is there a set of reciprocal sum **exactly one** with both endpoints selected, for which every missed adjacent pair has at least one site on a relaxed lower level?
3. Can the exact set in 2 be chosen with all the extra restrictions in the transfer below, for any one prescribed band?

For 2 to 1 simply fill every relaxed lower level. These positions divide the relaxed multiplier, so every test is preserved and all missed pairs are covered. The implication 1 to 3 is the construction below. The same equivalence holds under the short-pattern margins in the wider span. In all three questions one may prescribe the bits in the neighbourhood projection **outside the relaxed lower levels**. The construction keeps these bits together. The equivalence does not decide whether the exceptional pairs in 2 can all be covered while maintaining sum one.

## Unconditional transfer allowing a thin set of missed pairs

Suppose there is a word passing the one-digit test. In the central span $1.04\le h\le1.92$ there is a set with **reciprocal sum exactly one**, both ends selected, and the same bits at all short primes and at all highest-power sites of all high rows. It has the following further properties.

1. All successive gaps are at most four. Fewer than $10^7N^{1/6}/L$ gaps exceed two.
2. Every missed pair is incident with a member of a set $X$ of fewer than $10^7N^{1/6}/L$ positions. Each member is divisible by 4, is on an active lower level $v_p(x)=f$ with $k_p\le f<a_p,\ p\ge10^9$, and satisfies

```math
\lambda m<x<(\lambda+.01)m .
```

   Here **any one** $\lambda\in[1.01,2.50]$ may be prescribed before the construction. The bound on missed pairs is $2|X|$. The same position can be incident with two of them.
3. All high bits of the input outside $X$ that were selected remain selected. In fact the final high bits are exactly those produced by filling the relaxed lower levels and deleting only $X$.

For the wider span the same statement holds under the usual [mass margins](../../notes/edge-mass.md#result) for the input short prime pattern, evaluated on genuine words. The theorem uses the earlier explicit repair, preservation of high sites and mass argument on paper. The changes necessary for the permitted missed pairs are [given below](#why-the-mass-repair-can-keep-these-exceptions).

A version at **all** primes, even without a highest-digit test on primes below $10^9$, follows by deleting the entire active rows at those small primes first. In that variant the ends may move by a bounded number of positions, and the assertions about the locations and lengths of exceptional gaps require additional exceptions. We specify the bound [separately](#what-if-the-small-rows-are-also-untested).

## When no missed pairs are permitted

For a relaxed lower level $p^f$ put $K=N/p^f\ge p$. Call a multiple $x=p^f j$ with $p\nmid j$ free when it is interior and both neighbours are selected after filling off-row sites and all relaxed lower levels. If **every** such level has at least

```math
4(2\sqrt p+3)(1+K/p)
```

free positions, a full word on $D$ exists. All short, all highest-power and all other unrelaxed active bits can be left fixed through that step. Thus in the central span we obtain an exact word with the same short bits and the same highest-power bits of all high rows, by the fixed-site result. In the wider span impose the two mass margins as before.

In particular, if exactness fails for the given short pattern despite those margins, **every** input passing the weaker test has a level at which more than $.61K$ distinct omitted sites from **different prime rows, on bits outside the relaxed levels** block deletion. This counts actual omissions in a common choice. The assertion still applies if an arbitrary collection of the unrelaxed rows has first been legally reassigned while keeping coverage and the prescribed short pattern. The blocking prime rows can vary with the assignment.

A stronger family of exact sets has pairwise disjoint lists of missed pairs, with more than $N^{.1666}$ outputs when only fifth-power digits are relaxed. The one-step obstruction shows that a failure at a fifth-power digit forces actual omissions on more than $N^{.233}$ different external prime bases via the intervening rows. Both statements are unconditional paper implications.

A second, independent result separates the neighbourhoods of high rows. Its conclusion holds unless an explicit small-radical triple exists. It reduces simultaneous extension to separate extension at each high prime once a small exterior boundary is fixed.

## Proof of the local corrections

We use the elementary restricted sum bound in the following form. Let $A\subseteq\mathbb F_p$ have at least $s+\lceil(p-1)/s\rceil$ distinct elements, $s\ge1$. Every residue is the sum of $s$ distinct members.

Indeed, if $z$ were missing, the polynomial

```math
\left(1-\left(\sum_{i=0}^{s-1}T_i-z\right)^{p-1}\right)
                       \prod_{i<j}(T_j-T_i)
```

would vanish on $A^s$. Write $p-1=us+v,\ 0\le v<s$. Put $e_i=i+u$, adding one on the last $v$ indices. These are strictly increasing and below $|A|$, and their sum equals the degree. The coefficient at these exponents is

```math
-(p-1)!\frac{\prod_{i<j}(e_j-e_i)}{\prod_i e_i!}\ne0 .
```

To see this, expand the Vandermonde determinant and the top homogeneous power. Multiplying row $i$ of the resulting determinant by $e_i!$ gives the falling factorials of $e_i$ of orders $0,\ldots,s-1$. These are monic of successive degrees, so the determinant becomes the ordinary Vandermonde. On the other hand the coefficient must be zero. In coordinate $i$ choose any $e_i+1$ of the allowed values and sum the evaluations divided by the product of the univariate Lagrange denominators over the product grid. Any monomial of at most the stipulated total degree, except the target, is annihilated in a coordinate of degree below $e_i$. The target contributes its coefficient. This proves the bound.

For the narrow band take $s=4000$ at all relaxed levels. Among its positions $p^f j$ with $4\mid j$ there is a consecutive run in $j/4$ of length at least $.000325K-1$, since $m>.13N$. The band lies strictly inside $I$, by $2.51<e^{.99}$. Reduction modulo the odd prime $p$ gives at least $.000325p-2$ distinct **nonzero** residues. This exceeds $4000+\lceil(p-1)/4000\rceil$ for $p\ge10^9$. Inverting preserves distinctness. Choose one site per attained residue. All the candidate sites have exact level $f$, are distinct across levels, and lie in a single residue class modulo 4.

For the free-position assertion, simultaneous nonadjacency must also be arranged when many different bases are in play. Use the two-stage selection argument on these disjoint lists. In the first partition into blocks $\{2i,2i+1\}$, pair off the sites in each list, discarding at most one. Any $a$ pairs occupy at least $a$ blocks, so Hall's theorem assigns distinct blocks. Keep the corresponding member of each pair. Repeat on $\{2i+1,2i+2\}$. The remaining sites are mutually nonadjacent, with $\lfloor n/4\rfloor$ retained from an initial list of length $n$. A residue occurs at most $1+K/p$ times. With $s=\lfloor\sqrt p\rfloor$, the given bound leaves enough distinct residues, because $s+\lceil(p-1)/s\rceil\le2\sqrt p+2$, and the rounding loss before dividing by $1+K/p$ is less than one. The same restricted sum proof applies.

In either case fill all relaxed lower levels and all sites dividing $D$, preserving the input's highest digit and all unrelaxed tests. Start from the multiplier with exponent $a_p-1$ at relaxed active primes, $E_p$ elsewhere. The current numerator is integral. Process the relaxed levels in descending order at each base. At level $f$ the current multiplier $F$ has $v_p(F)=f$. Deleting a site $p^f j$ subtracts an integer

```math
F/(p^f j)\equiv (F/p^f)j^{-1}\pmod p
```

from $FR$, with common factor a unit. Indeed $j<N^{.333}$ divides $D$ and is coprime to $p$. Delete a subset giving the required class, then divide $F$ by $p$. At the end $DR$ is integral. In the free-position case no pair has been lost, since the chosen deletions were nonadjacent and their neighbours were selected. In the narrow-band case call the deleted set $X$. At this point the only pairs that could have been missed are incident with $X$.

The digit classification gives $p\le N^{1/6}$ and at most 16 lower levels per relevant prime. For $T=N^{1/6}$ one has $\pi(T)\le4T/\log T$. For example split at $\sqrt T$ and use $\sum_{p\le T}\log p\le T\log4$ from the elementary least common multiple bound in the parity proof. Thus

```math
|X|\le4000\cdot16\cdot24N^{1/6}/L
                                  <10^7N^{1/6}/L .
```

To check the failure count, each level has at least $.618K-3-K/p$ interior sites of exact level, since $b-m>.618N$. The free-position threshold is at most $(16/\sqrt p+24/p)K<.001K$. For each remaining position choose an omitted neighbour. It is on an unrelaxed row, possibly the highest level of a relaxed base. Two different indices $j,j'$ on this fixed level cannot have blockers with the same row base $r$. The common active power $r^{k_r}>N^{.667}$ would divide $\sigma j'-\tau j$ for signs $\sigma,\tau\in\{1,-1\}$, a nonzero integer of absolute value at most $2K<2N^{.333}$. This proves the claimed count.

## Why the mass repair can keep these exceptions

Let $B_0$ be the set of missed pairs immediately after the corrections to $D$. In the following argument a cover need only meet pairs outside $B_0$. Keep the original endpoints. The cubic transfer explicitly preserves every originally covered pair and every active bit. It takes this set to the $P(.667)$ grid, where $P(t)$ is the least common multiple through $\lfloor N^t\rfloor$.

For the local repair use the fixed-site version with all active high sites and both endpoints of all pairs in $B_0$ prescribed. In the present construction a missed pair has one end on an active high site and the other omitted on an active row because all off-row sites were filled. There are at most $4|X|<10^{-12}N^{.333}$ extra prescribed bits. More precisely every such bit already belongs to the neighbourhood projection, since each pair meets a high site. Thus we can and do protect **that entire projection**, with all its additional prescriptions on active sites outside the relaxed levels. Its two estimates suffice verbatim in the local and mass proofs. The only use of coverage in the freezing and counting proof is that **an old hole outside the protected set and its neighbours has both neighbours selected**. This is still true, since both ends of every exception were protected. Filling sites preserves all previously covered pairs, and every new deletion has both neighbours filled. Thus the same proof gives the grid at $P(.501)$, with the prescribed omissions and all other pairs covered.

The final mass proof uses these same protected sites. All its preliminary changes consist of fills and deletions with neighbours present and avoid the protected bits. The [low and high starting masses](../../notes/edge-mass.md#completing-the-word) can still use the extrema of **genuine words** with the short pattern only. Such words exist by the original input and give precisely the assumed margins. When imposing the protected and nondivisor prescriptions on the low word, fill neighbours of new omissions **only across pairs outside $B_0$**. At those pairs any prescribed neighbour so filled was selected in the prepared set. No fill across a member of $B_0$ is needed. These costs are no greater than the earlier bounds of three changes per site. The high assignment still fills every unprescribed divisor. Both reserves and all neighbour fills avoid the protected sites or agree with the prescribed bits, as in the earlier proof. The crossing and exact final deletions therefore work with all other pairs covered. This proves the claimed exact rational identity.

Each run of consecutive omissions in the final set of length at least two has every internal adjacent pair incident with $X$. Among four consecutive integers there is at most one member of $X$, since $4\mid x$ throughout. This cannot account for three consecutive missed pairs. Hence no run has length four, and at most $|X|$ runs have length above one. This proves both gap bounds.

## What if the small rows are also untested?

On an active row $p<10^9$, the cubic eligibility bound $K\ge(26p)^3$ at every multiple of three suffices for $p\ge29$, and $K\ge p^{15}$ suffices for $p\le23$. At the next multiple of three at or above $k_p$ the row is too short, even allowing the case of length below one. Thus the total number of active sites for $29\le p<10^9$ is at most $26^3\sum_{p<10^9}p^5$, and for $p\le23$ at most $23^{18}$. For this small-row variant use the uniform bound $B_* = 10^{60}$.

With **no** tests at the small primes, empty their active rows and fill off-row sites. This loses at most $2B_*$ pairs. If either endpoint is lost, trim back to the nearest retained site, at distance at most $2B_*+1$ by the original coverage. The same $N$ and same multiplier still work. To allow this trimming require $.991N\le b\le N$ and $1.05\le h\le1.91$, so the trimmed interval remains in the central span. Define the prescribed band relative to the new left end, using the same $\lambda$. The original input restricted to this trimmed interval need not itself be a word with both new ends, but the short pattern still admits a genuine word. Indeed fill every nonshort position. Short omissions are unchanged from the input, cannot be adjacent, and the trimmed endpoints are selected. Apply the same proof with the additional at most $2B_*$ missed pairs protected. Their endpoints are active since all off-row sites have been filled. Outside pairs incident with the emptied small rows the conclusions about missed pairs remain unchanged. This version makes no claim to preserve small-row bits or the original endpoints.
