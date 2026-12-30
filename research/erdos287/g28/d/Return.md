# Preserving both sides of a marked row at exact mass

**Paper theorem for review.** In a central interval one can prescribe arbitrary bits on many complete prime-power rows **and their neighbours**. The only compatibility tests needed are separate tests at the affected prime bases, each on a specified **whole** row. In particular all demands at one unmarked row must be met by one mask. There is no starting word, admissibility assumption on other pairs, or input grid witness.

This is the return step of the G28 argument. The [endpoint application](../Optimal.md) uses the same reserves with a different first denominator. The [two-zero example](Boundary.md) shows why checking one neighbour at a time fails.

## Statement

Write $N$ for the intended maximum, $m$ for the minimum, $I=[m,N]\cap\mathbb Z$ and $L=\log N,\ \ell=\log L$. Assume

$$
  L\ge4800,\quad 1.04\le \log(N/m)\le 1.92,\quad
  B=\lfloor\sqrt N\rfloor,\quad Q=\operatorname{lcm}(1,\ldots,B),
  \quad H=5\cdot10^{11}L\ell^6 .
$$

A row at $d=p^i$ consists of all multiples of $d$ in $I$. Call it short if $d>N/H$. We only use powers at most $N$ and exponents at least one.

Impose the following prescriptions, identifying coincident positions and requiring consistency.

1. Select both endpoints. One may prescribe **any** bits on **any number** of short rows.
2. Use at most $\lfloor L\ell^2\rfloor$ additional sets. A set can be one individual site, or any subset of
   $$
       \{x\in I:x\equiv h\pmod d\},\qquad
       d=p^i>B,\quad |h|\le N^{.24}.
   $$
   Choose any desired bits there. In particular the shifts $0,-1,1$ suffice for a row and the entire boundary in the interval. Empty subsets can be ignored.

At each prime $p$, take the **smallest** power $s_p$ among its short rows and its zero-shift rows from item 2. Include all short powers, even where the bits are unspecified. If there is no such power in either category, skip this prime. Require one subset $A_p$ of the row at $s_p$, extending every prescription in it, with

$$
                  s_p\nmid\operatorname{den} R(A_p),\qquad
        R(A)=\sum_{n\in A}1/n.                                      \tag{1}
$$

Here the denominator is positive and reduced, with $\operatorname{den}0=1$. On a top row this is the usual inverse sum modulo $p$. On a lower row the higher digits matter. A row with no prescriptions can take the empty selection. The test is on complete masks and does not ask for a selection outside these rows.

**Then there exists a set in $I$ meeting the prescriptions with reciprocal sum one if and only if all these tests pass.** One may keep the chosen $A_p$ themselves. The reverse implication preserves the endpoints as well as zeros. Both the tests and the conclusion concern the same joint pattern. Consequently any predicate on the stated sites can be carried through the equivalence by quantifying over the allowed patterns.

For a given set of marked rows with fixed bits, coverage of **all pairs touching those rows** can be required. Check two marked ends directly. For each marked zero prescribe a one at every unmarked neighbour in $I$. Apply the criterion with the additional sites counted as above. For this corollary it suffices to have at most $\lfloor L\ell^2/3\rfloor$ marked rows above $B$. The number of short rows which can be fixed without a boundary demand is unrestricted.

There is also a quantitative guarantee. Write $Y$ for all sites divisible by an ordinary prime $>N/H$, and $d_Y$ for the number of adjacent pairs of omitted sites within $Y$ in the chosen masks. An exact output can miss at most

$$
                            d_Y+600N/L^2                              \tag{2}
$$

adjacent pairs in $I$. The allowance may be very large. A specified edge covered by the pins cannot be one of those misses.

## 1. Local arithmetic

Different primes with powers $>B$ cannot share a site through $N$. At a single prime, all terms outside the $s_p$-row have denominator with valuation less than $v_p(s_p)$. Thus any exact sum satisfies (1). Conversely (1) suffices to start descending at this prime, because multiplying those terms by the next lower power gives a rational number integral at $p$.

Put $X=\{n\in I:d\mid n\text{ for a proper prime power }d>B\}$. We first complete **all** of $X$. Fix a base $p\le B$. Start with the chosen mask at $s_p$ if present. Otherwise start above its highest power with the empty sum. At each remaining power $d=p^i>B$ in descending order, select among the sites $dj\in I$ with $p\nmid j$. These are precisely the sites at that valuation. Here $k=N/d\ge H$. The higher terms multiplied by $d$ have a well-defined residue modulo $p$. Include prescribed ones at this level. The remaining task is to realize a specified residue by a subset of **free** $j^{-1}$ modulo $p$. This clears the current digit and permits the next step.

There are at most $L\ell^2+2$ pinned exact-level sites in this step. Pins from different bases in item 2 cost at most one site per translate by the Chinese remainder theorem, since the product of their two moduli exceeds $N$. A nonzero shift at the same base cannot meet this level, since its absolute value is smaller than both powers. A zero shift at that base either already fixed the current level or cannot meet its exact valuation. No short prescription remains at a free level. This argument also bounds the pins on a free ordinary row $p>B$ with $N/p\ge H$.

* If $p>k$, use the rectangular reserve below, erasing the pins.
* If $p\le k$, use the consecutive indices $.38k<j<k$, of length at least $.62k-1$. They are interior since $m<.36N$. When $p\le k/5$, even after removing multiples of $p$ and pins there are at least $p-1$ units. Adding any nonzero element as a subset option enlarges a proper nonempty residue set by at least one, by cyclicity. When $k/5<p\le k$, take the first $\min(p,\text{length})$ indices. After erasures there are more than $(p+1)/2$ distinct inverse residues. The set meets its reflection about the target in at least two points. At most one is a repeated summand, so two distinct terms work. For both estimates $L\ell^2+3<.001k$ suffices.

After descent the reduced denominator at $p$ divides the $p$-part of $Q$. All other factors of the sites used at that base already divide $Q$, since the cofactor of a power above $B$ is at most $B$. Thus these choices together have mass on the $Q$-grid. This construction does not assume the digits at different levels are independent.

An ordinary row at $p>B$ already covered by (1) contributes mass on this grid as well. Its cofactors are at most $B$. The other ordinary rows and the divisors of $Q$ remain to be dealt with.

## 2. Two reserves that avoid the pins

The inputs are the [G23 rectangular construction](../background/defect/rows.md) and [G23 small reserve](../background/defect/reserve.md). We spell out the changes. Both use the bounds $|\vartheta(x)-x|\le x/(2\log x)$ for $x\ge563$ and $\pi(x)<1.25506\,x/\log x$ for $x>1$, from [Rosser and Schoenfeld, Theorem 4 and (3.6)](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=7). These are external analytic inputs. No asymptotic prime-pair estimate is assumed.

### A rectangular set in each long row

For $d=p^i>B,\ k=N/d\ge H,\ p>k$, set

$$
 U=10^7L\ell^3,\quad V=128\ell,\quad R=1.2U,\quad T=1.25V,\quad
 \Delta=2^{\lceil\log_2(16\ell^2)\rceil}.
$$

Choose $\lambda$ a multiple of $\Delta$ in $[.5k/(UV),.6k/(UV)]$. This is possible since $10\Delta UV<H$. Use $j=\lambda rs$ with primes $U<r\le R,\ V<s\le T$. The indices are distinct, strictly above $.5k$ and at most $.9k$. Write $a,b$ for the prime counts. The bounds in G23 give

$$
 a>.15U/(4\ell),\quad b>.08V/\log T>10,\quad ab<2UV,
 \quad (3a/4)\log U>\log(pR),\quad (b/2)\log V>\log R .
$$

The only required size restrictions on the modulus are $k<p\le N$, also valid for this use on a proper power. In particular every index is a unit. The number of erased sites is below $ab/32$.

For completeness fix $0<h<p$ and let $c_{rs}$ be the centred integer representing $h/(\lambda rs)$ modulo $p$. If fewer than $ab/16$ cells have $2T|c_{rs}|\ge p$, more than $3a/4$ rows have more than $3b/4$ cells with the opposite inequality. On the latter cells of one such row the integer $rsc_{rs}$ is constant. Its differences are divisible by $pr$ and smaller in absolute value than $pr$. Between two such rows the constants agree modulo $p$ and their difference has all the common column primes as divisors. The latter product exceeds $R$ and the difference has magnitude below $pR$. So these constants coincide. The common nonzero integer is divisible by the product of the corresponding row primes, exceeding $pR$, a contradiction.

After erasure the sum of squared normalized distances is at least $ab/(128T^2)>L$. A random subset's nontrivial Fourier coefficients therefore have modulus below $e^{-2L}$, using $|\cos(\pi t)|\le\exp(-2\|t\|^2)$. Their total modulus is below one. Finite Fourier inversion supplies every residue.

On the remaining ordinary rows denote the unerased sites by $J_p$ and put $J=\bigcup J_p$. They are even and lie in $(.5N,.9N]$. A useful stronger count than divisibility by $\Delta$ alone is

$$
                 |J|\le 2UV\,\pi(N/H)<.01N/(L\ell^2).                \tag{3}
$$

Indeed $2UV/H=.00512/\ell^2$ and $\log(N/H)>.988L$.

### A small grid reserve avoiding all prescribed sites

Use the [G23 blocks](../background/defect/reserve.md#construction) for each highest prime power $q\mid Q$ of its base. Then $N^{.25}<q\le\sqrt N$, since $q$ times its base exceeds $\sqrt N$. Set $H_0=64L$ and $Z_q=\sqrt{.5N/(qH_0)}$. A block consists of the sites $quvt$, where $u<v$ are a fixed pair of primes from $(Z_q,1.05 Z_q]$ and $t$ runs through the primes from $(H_0,1.5H_0]$, excluding the base of $q$ throughout. There are more than $N^{.24}$ eligible primes for $u,v$, giving more than $N^{.47}$ candidate blocks at each $q$. Every site divides $Q$.

At fixed $q$, a translate of a different base meets at most $N/(qd)+1<N^{.25}+1$ candidates counted as **sites**, by simultaneous congruences. At the same base a nonzero shift is impossible since $|h|<q$, and at shift zero membership would contradict divisibility by $Q$. The short rows also miss these sites. A single site belongs to at most $L^2$ blocks since its prime factors give at most $L$ choices each for the base and $t$. Remove any block containing a pin. This costs at most

$$
                     (L\ell^2+2)(N^{.25}+1)L^2 < N^{.30}
$$

blocks at each $q$. We can still choose $\lceil N^{.4}\rceil$ blocks per $q$.

The [Fourier proof](../background/defect/reserve.md#fourier-argument) applies without any weakening. Each chosen block has its original full $t$-range. In particular the product of common column primes for any two blocks exceeds $N$, and a failing power still gives at least $N^{.4}$ bad incidences before the multiplicity correction. The resulting union $C\subset(.5N,.83N]$ avoids all pins. It satisfies

$$
 |C|\le N^{.905},\qquad N^{-.12}\le w=R(C)\le2N^{-.095},
 \qquad [w/3,2w/3]\cap Q^{-1}\mathbb Z
              \subseteq\{R(F):F\subseteq C\}.                         \tag{4}
$$

There is no intersection with $J$, whose members contain primes above $\sqrt N$.

## 3. One path to exact mass

Keep fixed all of $X,Y$, the chosen ordinary whole rows, and the other prescribed bits. These constitute the permanent set $P$. The [elementary size bounds](../background/defect/README.md#reserving-sites) give

$$
 |X|\le L^2N^{.75},\qquad R(Y)\le1.05h(1+\log H)/L<.012h,
 \qquad h=\log(N/m).
$$

The first bound sums $N/n^a$ over integers $n>N^{1/(2a)}$ and exponents $a\ge2$. The second sums prime reciprocals for each cofactor through $H$ using the displayed theta bound and $\log(m/H)>.988L$. Outside $X,Y$, at most $2(L\ell^2+2)(\sqrt N+1)$ additional sites are permanent, counting also the whole rows specified by zero shifts. In particular $R(P)<.012h+1/L^3$.

Choose one of the two parities uniformly in $I$. Impose the permanent bits. When a permanent deletion occurs fill its nonpermanent neighbours. A permanent zero that was already zero in the initial word needs no such change. The only possible misses now have both sites permanently zero. For a prescribed one, expected added mass is at most $1/(2n)$. For a prescribed zero it is at most $(1/(n-1)+1/(n+1)-1/n)/2<.501/n$. Repeated fills only lower the cost. Choose a parity meeting this average bound. Include all of $C,J$ and the free neighbours of $J$. The mass is at most

$$
        (h+1/m)/2+.501R(P)+w+3.01R(J)<1 .
$$

Fill every remaining free site one at a time. At each step, including the first, **recompute** a deletion subset of each $J_p$ giving zero cofactor sum modulo $p$. Use a fixed rule for each row, for instance the first such subset in increasing binary order. These deletions do not accumulate. The corrected mass always belongs to $Q^{-1}\mathbb Z$. The last corrected mass is at least $h-R(P)-R(J)>1+w$.

One addition affects at most one row correction, so an upward jump is at most $8/N+2/\sqrt N<w/6$. At the first crossing of $1+w/2$, the excess is a grid value in $[w/2,2w/3]$. Remove a subset of $C$ of this exact mass by (4). This proves the asserted sum, with all prescribed bits unchanged.

For (2), charge every pair touching $P\setminus Y$ at most once, at cost at most $2|P\setminus Y|$. Without corrections all remaining misses are counted by $d_Y$. The $J$-deletions cannot touch each other. Their neighbours outside $P$ were filled. The [G23 contact bound](../background/defect/contacts.md#application) costs at most $560N/L^2+2N/L^3$ for the two orientations against $Y$, and holds also for the unerased subset of each rectangle. The final deletion costs at most $2|C|$. These bounds give (2). This last quantitative estimate uses a separate two-linear-form upper sieve. Exact realization of the specified bits does not require it.

## Limits of the construction

The construction retains any covered pair specified via the pins, even when its exterior member would otherwise have served in a reserve. Equation (2) does not prevent other misses. Preserving every edge would still require controlling contacts with the deletion sites or a stronger feasible starting assignment. The [boundary examples](Boundary.md) illustrate why the joint test matters.
