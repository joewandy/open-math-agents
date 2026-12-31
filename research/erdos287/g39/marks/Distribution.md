# Distribution for the marked comparison

> In the G41 argument, use [the direct sieve estimate](../Sieve.md) for the expectation bounds and [the marked corrections](../marks/Review.md). The historical constants in this note apply to their own parameters.

This gives the prime and product estimates **used** at the [G35 cutoff](../../g35/Theorem.md), without assuming the earlier adapted dispersion estimate. It uses the [signed classical square](../Spectral.md) for a smooth factor and one additional external input, [Peng v1, Appendix A, equation (22)](https://hexagonmath.org/pdf/2612.00039v1#page=26), in the two-column calculation. The two bounds are used at different stages. We rely on the displayed spectral result as a theorem. We have not independently proved its trace-formula derivation.

## Exact support

Keep $k=11\cdot2^{5665}$, $J=5669$, and the endpoints and fixed class of [G35](../../g35/Theorem.md) with the [single reservation](../../g35/Classical.md). The result here is (6) of [Preparation](../Preparation.md), at both endpoints, with the following two choices. The primality weight in the first version is $\Lambda$. The auxiliary modulus is squarefree, at most $X^{.019}$, with every choice of the other roots and the same bound on $\gamma(q,b)$. The fixed class and partner root are in the coordinate being counted. Only disjoint products with all primes outside $W'F$ occur.

* In the direct count fix a labelled subcell of [Prices](../../g35/Prices.md). Use the product of its distinct prime marks, each in the specified interval. On the remaining primes use any one of the short and long **products** in the signed comparison there, with the endpoint and level of that cell and the actual product of the marks in the long level. Include the empty cell. The three terms of a lower comparison are taken separately. Each assignment has weight bounded by one before the external signed scalar and factorials. All repeated occurrences of a bin have separate slots.
* In the reverse count, $a(u)$ counts the ordered factorizations for a fixed negative profile, divided by the multiplicity factorials. Use the full unrestricted sum $\sum_{u\le x}a(u)$ in place of the numerator $x$ of the main term in (6). Use the short upper sieve and a long upper sieve at .553 or .560 as designated **before** the sum, and optionally .5596 under [the additional rule](../Transfer.md). The terminal exponent is $1/4$. One labelled prime from the profile is distinguished, and the remaining product has coefficient at most one. Indeed after fixing that slot there are no more orders of any multiset than the original factorials. Repetitions can be included in this upper estimate. The smallest prime of any product is $>x^{.055}$, and there are at most 17 factors on these intervals. Thus $|a(u)|\le17$ on $u\le2x$. The distinguished prime has exponent between .05 and .27 after product normalization. In the fallback use the smallest bin of a profile with at least four slots, so its lower endpoint is at most $(1+10^{-10})/4$ and its width is $1/68$. In all cases we use only the bounds $.05\le\nu\le1/3$. No ordering within a bin is imposed.

The error permitted in either assertion is $x\exp(-v^{.01}/4)$ **before** multiplication by any profile coefficient or polynomial scalar. The proof concerns these particular products only.

## Small complete moduli and the fixed class

The entire argument of [Characters](../Characters.md) has the necessary scale since $\log v>5000J k^2$ and the same inequality for $\log F$ holds. Use $\tau=5\cdot10^{-11}$, the small-modulus cutoff of Preparation and $H=x^{1/2-\tau/2}$. In the direct case (2) and (3) apply without change.

For products use the following details to justify the replacement. A retained box has a prime in an interval of scale $N_1\ge x^{.054}$ and the other variable of scale $M_1\le x^{.946}$ with $N_1 M_1\le x$. The long coefficient depends on that variable alone. For each primitive nonprincipal conductor $r\le R_c$ avoiding the reservation, apply the progression estimate of Characters modulo $Wr$ and partial summation to the prime interval. Subtract prime powers at cost $10\sqrt{2N_1}v^2$ and primes dividing any imposed modulus at cost $10v$. The absolute short sum is at most $N_1\exp(-v^{.4}/10)$. The same works for a twist by a fixed-class character in (5), using modulus $WrF\le\exp(3v^{.1})$ and $r>1,\ (r,F)=1$. The contribution from the principal character is the actual count with unit restriction. For the sharper reciprocal totient constant used below see the [calculation in the supplementary review](Review.md). For the discarded nonunits of an integer $u$ all prime factors are $>x^{.055}$ and none divides $F$. Summing $1/\varphi(l)$ over $l\le x$ sharing a prime with $u$ thus costs at most $40(1+v)x^{-.055}$.

In a primitive block $U<r\le2U,\ R_c\le U\le H$, fix the complementary modulus $d$, inducing from $r$ to $rd$. Keep the restrictions at $d$ on the two sequences, and bound the sum over characters with weight $1/\varphi(rd)$ by Cauchy and the multiplicative large sieve, giving at most

```math
\frac{\sqrt{(2N_1+4U^2)(2M_1+4U^2)}\sqrt{4N_1 M_1}}{U\varphi(d)}.
```

After summing $d$ this is bounded by $10^3(1+v)^2(x/U+\sqrt x\,U+x^{.974})$. The conductor grouping and dyadic count of Characters now give the analogue of (3) with the unrestricted main numerator. With $|a(u)|\le17$, the trivial discrepancy bound $100x(1+v)^2/l$ still holds. Use the same weighted Cauchy step. For the single fixed class alone use the short-prime estimate just given and $(u,F)=1$. In the large boxes we can therefore restore the fixed-class product with its moving unit condition in the comparison, at the cost of the fixed-class error and the above $x^{-.055}$ relative loss after summing. All these absolute savings absorb $E_{.015}^{10}$ boxes. For (5), the short prime bound replaces (4), and the large-sieve estimate in (5) is unchanged.

Here one may first discard the products below $x/E_{.02}$ and boxes meeting a boundary on the full sum as described next. In particular products fitting a long bin but falling outside the chosen endpoint are not counted in the arithmetic main term.

## From marked slots to the two arithmetic sums

At an accepted divisor $t$, each prime in it has at most six roles in the long range, one of at most five marks or the ordered tail. Thus multiplicities cost at most $6^{\omega(t)}$ before separation. For any one subcell the required global truncation uses at most order 8 on a main linear value in place of 4 in Preparation. Even after squaring, restricting $\omega$, and allowing the eight-factor convolution, order 100 suffices. The $J+4$ reciprocal exponent there may be increased to $J+10$. All the resulting bounds use (3) and the same global moments. For the product version perform the multiplicity and endpoint estimates directly with $|a(u)|\le17$. Partition just the distinguished variable and the remaining product into the short intervals of Preparation. No convolution identity or Möbius coefficient is needed there. Keep the actual ranges for all character comparisons. Apply Cauchy globally across the discarded bands BEFORE multiplying any per-box bound. This proves the same discarded-term estimates and the same coefficient truncations for the direct and reverse terms.

Use the [marked placements](../../g35/Packing.md), with [the inherited rules](../../g23/weighted/distribution.md) on the cells at their old levels. We spell out the small differences in the arithmetic argument.

1. The G23 levels have $b\le .9236-1/3<.590267$, and the raised ones have $b\le.578$. The Type I bins on unchanged cells can use .184999 and .405995 before enlargement and the short divisor. They suffice by the concatenated doubling test. On raised cells first place the marks under .185 and .405, and complete at these two capacities by the doubling test for the tail at $b-\sum\text{marks}$. The actual first bin **can need** .185001 after dyadic enlargement. Use this bound and .406, with sum at most .591 for the exponents actually used. The argument in [Smooth](../Smooth.md) still works, since [Marks.smooth](Marks.lean) verifies each of its cost and spectral conditions with this allowance. This includes the condition that the dual length be inside the level by .002.
2. In Type II use first capacity $w_0=\nu-\theta-.000002$, unrelated to the wheel. The lower and upper placements in [G35](../../g35/Packing.md) all have $0\le w_0\le1/3$. In the .560 switched rule, the bin is one of the named bins through 15. In the .553 fallback the six-slot plan of Preparation needs only $0\le w_0\le2(.553)/3$. This also covers a smaller designated prime with exponent above .24. To see the four G35 tests at .553, $4b/9\le u(b)$ and $2b/3\le.9236-b$, where $u(b)$ is the middle bound of G35. In all cases except the optional .5596 transfer the inequalities of [Marks.slots](Marks.lean) now hold. Indeed $3u+2b\le1.9236,\ 624b+551u\le256(1.9152875)$, and $u+.000001<.342$ for $b\ge.45$. The optional rule has [its own return test](../lean/G39Costs.lean).
3. On the direct side sort the **actual** marks on one witnessing tuple when using the ordered-statistic rule. Independently sorted lower and upper endpoints enclose each order statistic. Assign the resulting **labelled slots** to bins once on the whole dyadic box. Their order need not be the same at other points. No inequality testing the success of this assignment is inserted into the coefficient. A slot's length can grow by at most a factor of two from that witness. The entire enlargement in each individual or joint bound is below .000001 since fewer than $10^{13}$ slots have ideal length at least $10^{-12}$ each in units of $\log X$. The short divisor costs a further .000004. The defined constraints on intervals, prime order, the product of all marks, cubic prefixes, $2z\le b-\sum\text{marks}$, and the shortened endpoint (square the largest long prime) are all among the separated integer tests in Preparation. Even the lower sieve uses only interval tests at the even prefixes. Distinctness follows from squarefreeness and coloring. In particular the factor $\rho_q(a,h)$ of (13) has no new dependence on either free variable.

For Type II let $s,d,f$ denote the shared, middle and last log lengths as in [Columns](../Columns.md), $R=x^{d+f}$, $S=x^{s+\theta}$, $\xi=s+d+f$ and $\beta=\nu-\theta+d+f$. We have proved

```math
\begin{gathered}
 s+\theta\le\nu-.000001,\quad \xi\le\beta\le.59031,\quad d\le.342,\\
 2\beta-d\le.92362,\quad 2\beta+3d\le1.92362,\qquad
 624\beta+551d\le256(1.91531).
\end{gathered}
```

No individual upper limit .38 on $f$ is needed. The pilot calculation in [ledger.py](../ledger.py) used that extra restriction when challenging the classical bound. The [new calculation](envelope.py) drops it for the proof. In particular $SR\le x^{.610}$, $SR/x^{1-\nu}< x^{-.05}$. Thus the comparison, removal of bad pairs, restoration in the means only, and application of (5) in Columns go through. The short prime itself has the required roughness and supports (5) with either of the remaining masks. All of (12)–(14) and the determinant counts in [OffDiagonal](../OffDiagonal.md) are unchanged. The estimates through (14) need no particular theorem on complete sums.

## Averaged spectral payment

The change after (14) is essential. Instead of (S) on the second square, choose Peng's cutoff of order $10^{20}$ for the majorizing square on $c,z$ before opening it. In Peng's notation this is $\phi(t)=\upsilon(2-2t)\upsilon(t-4)$. It is nonnegative, one on $[1,4]$, vanishes outside $[1/2,5]$ and meets the derivative bound of Spectral. No comparison of two signed sums with different cutoffs is made. Use the identical phase of (13) after differencing. In the order $u,v',w,c,z$ of Spectral the resulting complete sums have lengths

```math
U=A_1^2,\quad V'=1,\quad T'=K A_1 H,\quad C=NR,\quad D'=N x^f,
 \qquad A_1=x^d,
```

up to the losses specified in OffDiagonal. The integer $v'$ is exactly one. The coefficient indexed by $u,v',w$ is complex and independent of $c,z$. It includes the signed assignments and the multiplicity after summation over $\Delta$ allocations for fixed $\Delta$, or these boundedly many allocations may be taken separately with the earlier loss. The term with zero determinant has already been removed and paid with every $q$.

Split the positive and negative $w$ into dyadic windows of size $T$ up to a constant times the actual $T'$. Complete in $z$. At zero Poisson frequency use the Ramanujan calculation of Spectral, of squared size $D'^2 T U$ times logarithms and the squared coefficient norm. For nonzero frequency keep **whole** windows $P$ as in Spectral, through $100 x^{10^{-15}}\max(1,P_0)$, with $P_0=V'C/D'$. Its tail proof applies verbatim. At each sign and window we use [Peng (22)](https://hexagonmath.org/pdf/2612.00039v1#page=26) with
$L=UV',\ Y=CV'\sqrt U/\sqrt{PT}$.
The statement for $Y\ge10^7,\ 1\le P\le L^{375/512}$, with $r_0=7/64,\ \alpha=1/16$, gives an absolute bound per unit coefficient norm of

```math
e^{10^7}(1+\log(2Y))(1+\log(2L))D'U\sqrt{V'P}
 \sqrt{(1+P/L)(1+T/L)}\min(1,(P_0/P)^2)
 \sqrt{\max_{L\le l\le4L}\tau_2(l)}
 \max(1,(C^2V'/L^{2-\alpha})^{r_0}).
```

Here we use the **averaged** option in that equation. This is an external statement about a complete sum with arbitrary coefficients on those three indices. Its proof in Appendix A uses the Kim–Sarnak bound and two changes of level. We make no assumption about prime distribution for a new weight.

For a surviving first Poisson frequency, $h_*=\log_x H\ge-.000001$. Put $t_*=\log_x(KA_1H)$. In ideal log lengths $P_0$ has exponent $d$ and $L$ has exponent $2d$. [Marks.payments](Marks.lean) proves

```math
h_*<.22,\quad h_*-d<-.037,\quad d>.037,\quad
 t_*<2d-.01,\quad d+.000001<(375/512)2d,\quad
 \nu+d+f+d-(d+t_*)/2=1/2 .
```

These put every kept window inside the required range, even with the $10^{-14}$ first and $10^{-15}$ second enlargements and the bounded factors of Spectral. Smaller $P,T$ increase $Y$, with its upper bound still below $x^3$. The product of the two square-root factors involving $P/L,T/L$ is at most two. Use $\sqrt P\min(1,(P_0/P)^2)\le\sqrt{P_0}$. The constant, number of windows, logarithms and divisor factors fit $x^{10^{-12}}$ as in Spectral.

Combining with (14) and the determinant norm gives the following relative exponents, before taking the square root in (14).

```math
\begin{aligned}
 E_0&=2\beta-d+4\theta-1<-.0003,\\
 E_1&=2\theta+\tfrac32 d+(\xi+\beta)/2-1<-.00018,\\
 E_a&=E_1+\tfrac7{64}\left(2(\beta+\theta)-\tfrac{31}8d\right)<-.00018,\\
 E_3&=E_1+(t_*-3d)/2<-.00018 .
\end{aligned}
```

These are respectively the zero determinant, the ordinary nonzero bound, the alternative branch of the maximum, and the Ramanujan term. For instance, before the complete sum the exponent is $p=1.5\theta+(s-\nu)/2-1$. Adding $\nu+f+2d+d/2$ gives $E_1$. Bounding $\xi$ by $\beta$ gives
$E_a\le(2+7/32)\theta+(624\beta+551d)/512-1$.
The [exact tests](envelope.txt) also start from the separate lengths rather than these simplified exponents.

Charge $10^{-8}$ for all the changes to log lengths, frequency separations and preimage losses as at the end of OffDiagonal. The remaining squared term saves $>.00017$ in the exponent. Return through Columns with the refined $MS E_{.04}$ long norm. The same argument as for (6) gives less than $x\exp(-.2v^{.045})$ per separated box. Counting the boxes, original truncations and boundary errors gives the asserted total. This proves both versions used in the signed comparison.
