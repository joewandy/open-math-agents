# A test with fewer coupled choices, including the narrow margin

**Paper result for review.** Assume the preparation and lifting estimates of [G9](../notes/edge-mass.md) in their stated range. No estimate on a simultaneous prime hit is assumed in this reduction. Fix integers $N,m$ with $L=\log N\ge 10^6$ and

```math
.139N<m\le .37N,\qquad I=[m,N]\cap\mathbb Z .
```

Write $s=\lfloor\log_2 N\rfloor,\ A=s^{19},\ \ell=\log L$. Use

```math
P=\operatorname{lcm}(1,\ldots,\lfloor N^{.501}\rfloor),\qquad
  B=\operatorname{lcm}(1,\ldots,A),\qquad
  \epsilon=10^6/s^{11}.
```

In particular $A<L^{20}<\sqrt N$, $B\mid P$, and $5000/L^{11}<\epsilon<10^{-6}$, since $L<s<1.45L$ and $5000(1.45)^{11}<10^6$.

A word selects both ends and hits every adjacent pair of $I$. Write $R$ for reciprocal sum. Call $T$ the sites divisible by primes $p>N/A$, with one row per prime, and $J=I\setminus T$. These rows are disjoint since $N/A>\sqrt N$. Put $j=n/p$ on a row, so $j<A$. Use the following two types of witnesses, requiring the **same choices** throughout each test.

* Record at most $\lfloor\epsilon N\rfloor$ distinct omissions $O$ in $J$. Keep the remaining sites of $J$. Require $P R(J\setminus O)$ integral.
* On every row in $T$ choose one set of positions $p j$. Require $\sum_{\text{chosen}}1/j=0\bmod p$ on that row. Write $Y$ for the union. Require $(J\setminus O)\cup Y$ to be a word.
* Accept a **direct witness** if $R(J\setminus O)+R(Y)=1$. Accept a **repair witness** if

```math
R(J)+R(Y)\ge1+\epsilon .                  \tag{1}
```

The distinction is essential. Only (1) fills all the ordinary holes when computing its comparison mass.

**Claim.** A word of mass one exists if and only if either witness exists. This remains true for each fixed short pattern, including any prescribed zero bits. No exception is left for the thin margin at one. [The elimination](Eliminate.md) checks both conditions in deterministic time $\exp(O(N(\log\log N)^2/(\log N)^2))$, including when all the possible starts in this range are tried. This is smaller than exponential in the cap. It remains far too large to evaluate at either G37 assignment.

## Two consequences of the older input

The reciprocal contribution of an allowed row is an integer multiple of $1/B$. Indeed $\sum B/j$ on the chosen positions is an integer divisible by $p$, as $B$ is a unit there. In any word on the $1/P$ grid the row congruence is necessary. Multiply by $p$ and reduce at $p$, using the fact that $p$ is absent from $P$ and is prime to all denominators outside the row. Consequently the separate grid test on $J\setminus O$ and the row tests are together equivalent to the grid test on the word.

For any pattern attained by a grid word, let $r_-,r_+$ be the least and greatest reciprocal sums of words with this pattern **without** the grid restriction. The right endpoint is $r_+=R(J)+R(Y)$. A useful left bound follows already by taking odd sites, removing prescribed zeros, inserting their two neighbors, and adding the remaining prescribed ones and the endpoints. The prescribed zeros cannot be consecutive or include an endpoint. The odd sites have mass at most $1/m+\tfrac12\log(N/m)$ by integration over intervals of length two. The extra cost is at most $2|T|/m+2/m$. In the [short mass estimate](../notes/edge-mass.md#consequences-for-the-span),

```math
R(T)\le 1.05\log(N/m)(1+20\ell)/L<.001.
```

The bound decreases in $L$ here. Hence $|T|\le .001N$. More precisely $2\cdot1.05\log(N/m)(1+20\ell)N/(Lm)<.0084$ since $\log(N/m)<1.974$, $L\ge10^6$ and $\log(10^6)<14$. Thus $r_-<.996<1-\epsilon$. Also $.99<\log(N/m)<1.974$, as required by G9. Under (1) both margins of [G9](../notes/edge-mass.md#result) hold. This proves sufficiency for a repair witness. Sufficiency of a direct witness is immediate.

## A dense grid representative for each attainable pattern

Here we make a different use of the [preparation](../notes/edge-mass.md#preparing-the-input-on-the-smaller-grid) and [small reserves](../notes/edge-mass.md#making-the-final-correction-inexpensive) in G9. Start with **any** grid word. The input supplies a divisor $Q$ of the least common multiple through $\lfloor\sqrt N\rfloor$, primes $p$ in a set $\mathcal L$ with $\sqrt N<p\le N/A$, and

```math
D=Q\prod_{p\in\mathcal L}p.
```

It supplies a word $U$ on the $1/D$ grid with the initial short pattern, fewer than $201N/L^{14}$ nondivisors of $D$ outside $T$, and disjoint interior even pools $V_p$ of total size at most $N/L^{11}$. Each site $pj$ in $V_p$ has $j\mid Q$. Inverse sums on that pool attain all residues at $p$. Every nondivisor of $D$ neighboring the pools is selected in $U$. These are exactly the properties summarized in the [earlier recovery proof](../g23/abundance/recovery.md#the-preparation-from-g9). The objects may depend on the input word.

Fill every divisor of $D$ in the interval, keeping all nondivisors as in $U$. Call this word $U^+$. The number $z=D R(U^+)$ is integral. At each $p\in\mathcal L$ delete a subset of $V_p$ with inverse sum congruent to $z(D/p)^{-1}\bmod p$. This is possible since $D/p$ is a unit at $p$. Changes at other pools contribute zero to the numerator modulo $p$. The resulting numerator is divisible by the product of these distinct primes. Thus the remaining word is on the $1/Q$ grid, hence the $1/P$ grid. All deletions are interior with selected neighbors because every pool site is even and all its neighbors were filled or already selected. No site in $T$ has changed. Outside $T$ the number of omissions is at most

```math
201N/L^{14}+ N/L^{11}<2N/L^{11}.                \tag{2}
```

This assertion concerns the grid. In general this dense representative will have mass different from one.

## Why the last margin is covered

Given an exact word keep its entire short pattern $Y$. If (1) holds, use (2) to supply the sparse grid witness for repair. If (1) fails, the actual word itself is a direct witness. In fact

```math
|O|/N\le R(O)=R(J)+R(Y)-1<\epsilon.
```

There is no rounding of the target and no inference from a real interval to a discrete sum in this second case. Together with sufficiency this proves the claim.

## Application and limits

For any $N$ an exact word must have $m\le 1+N/e$ by the integral bound on its mass. For $N$ with third natural logarithm at least 65, the [G36 early-start argument](../g36/Theorem.md) rules out $m\le .139N$ on its paper inputs. In particular $L>10^6$ there. Both $N=42\cdot30^{2^{2^a}}$ with $a=434,8200$ meet this condition since $L>2^{2^a}$. This covers all starts for the **equivalence** when using G36. Using the [G39 result](../g39/Theorem.md) at the larger cap permits restriction to $m>.332N$. Neither prime argument is needed within the stated range of the lemma. No exact word or universally false test at those two integers is inferred.

The older [span result](../notes/edge-mass.md#consequences-for-the-span) left a strip for its decision by two extremal masses alone. The added information here is a sparse set of actual omissions plus one common attainable mass. The [asymptotic method](../g31/Return.md) used a different system in a range stopping at $.35N$. This reduction has an explicit scale and handles the narrow edge. It retains the paper input on repair, which is distinct from an unconditional computer verification of the reduction.
