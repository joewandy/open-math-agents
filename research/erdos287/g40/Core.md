# Which rows can affect an omitted pair?

**Paper theorem for review.** This makes the [asymptotic argument](../notes/sparse.md) effective, replaces its two local estimates and uses the smaller input grid of G9. All choices of rows can be made from $N$ alone. The proof needs no conjecture on correlations of primes. Separate inputs and remaining decisions are given below.

Let $L=\log N,\ \ell=\log L,\ \log\ell\ge300$. Put $P=\operatorname{lcm}(1,\dots,\lfloor N^{.501}\rfloor)$. A grid selection has $P$ times its reciprocal sum integral. An exact selection has reciprocal sum one. Let $I=[m,N]\cap\mathbb Z,\ .139N<m\le .37N$. Always select both endpoints. A missed pair is an edge $\{i,i+1\}$ of this interval on which both sites are omitted. **Any** subset of edges may be required to be hit.

A row consists of every multiple through $N$ of the first power of one prime above $N^{.501}$, if the power does not exceed $N$. The rows are disjoint. Call the row ordinary if this power is the prime $q$ itself and write $K_q=N/q$. The other rows are called power rows. A mask $Y$ on a row selects only sites in $I$ and must satisfy

```math
P\sum_{n\in Y}1/n\in\mathbb Z.                 \tag{1}
```

For an ordinary row this says $\sum_{qj\in Y}1/j=0\bmod q$. For a power row use the whole row in (1), including all higher powers. Reduced denominators in (1) can only involve the prime of the row. Consequently (1) is necessary on each row of a grid selection and the tests together suffice. Sites off all rows divide $P$.

## What the test preserves

Take the constants in [the counting lemma](Many.md) and the $B,x,y$ of [the G23 support theorem](../g23/abundance/supports.md). The following construction retains

* every ordinary row with $K_q<K_0$, where $100x\le K_0<2\cdot10^{15} y$, and
* some further ordinary rows and all power rows, together of size less than $N/L^{10}$.

Choose one mask per retained row satisfying (1) and containing any interval endpoint on that row. Require every requested edge between retained sites to be hit by these same masks. **This test is necessary and sufficient for a grid selection.** In fact every choice of such masks extends, and every edge with a nonretained end can be hit simultaneously. Thus one may take precisely the misses of the retained choices.

In the range

```math
1+(\log y+2200)/L\ \le\ \log(N/m)                         \tag{2}
```

**the same test decides exact existence**, assuming the cited G9 and G23 paper inputs. In particular the inclusion-minimal sets of misses coincide for the retained test and the exact problem. The gap can depend on the list. The exact conclusion concerns the requested edges and endpoints. We do not need all exceptional masks to survive the mass adjustment. See [the lift and its limits](Lift.md).

The thresholds include the two G37 assignments. Indeed $N=42\cdot30^{2^{2^a}}$ has $\log\ell>a\log 2+\log\log2>300$ at $a=434$ and $8200$. The test is applicable even if no grid selection exists. The range (2) includes $m\le .36N$ in the stated domain, but need not cover the latest starts. For those starts [the sparse witness](Sparse.md) keeps the actual mass condition.

## Choosing the cutoff by integer arithmetic

Write $c_w$ for the number of distinct rational sums from subsets of the reciprocals of integers in $(w/2,w]$. Thus $B=\sum_{w\le\ell/8}(\log c_w)/w$, with dyadic $w=1,2,4,\ldots$. Recall $s=\lfloor\log_2N\rfloor,\ u=\lfloor\log_2s\rfloor,\ A_0=su^3,\ C=10^7,\ R=s^C$. Set

```math
B_*=\sum_{w\le u/16}\frac{\lceil\log_2 c_w\rceil}{w},
       \qquad K_0=10^{11}\left\lceil su/B_*\right\rceil .
```

At most one last dyadic term of $B$ is lost, of size at most $(\log2)/2$, while the first term stays. Thus $B/3\le B_*\le4B$ by rounding and changing base. Hence $L\ell/(4B)\le\lceil su/B_*\rceil\le8L\ell/B$. These bounds and $\log2\le B<1+\log\ell$ give the asserted inequalities using $x=\lceil10^8 L\ell/B\rceil,\ y=\lfloor L\ell/(1000B)\rfloor$. In particular $L<K_0<A_0<s^{19}$.

Retain all power rows at a cost below $N^{.76}$. To see this, for each exponent $2\le a\le L/\log2$ bound $\sum_{n>N^{.501/a}}N/n^a$ by its first term plus an integral, at most $N^{.499}+N^{1-.501(1-1/a)}/(a-1)$. Keep these sites protected at every step below. Protection means never using an adjacent site as a deletion centre.

## Long rows

Start with all ordinary rows of length $K_q<R$ protected. For $K_q\ge R$ work in $J=[N/2,3N/4]$. Tag $qj$ if $j$ has a prime factor above $L^6$. Equivalently one can tag using the slightly stronger, integer threshold $s^6$, which we do for the algorithm. Fewer than $2\cdot10^{-6}K_q$ positions in $J$ are untagged. Indeed over $j\le K_q$ the sum of logs from prime factors through $s^6$, counted with multiplicities, is bounded by

```math
K_q\sum_{r\le s^6,\ r\ {\rm prime}}\frac{\log r}{r-1}
                  < 10K_q\ell .
```

Use partial summation with $\vartheta(v)\le1.017v$ as in [G9](../notes/effective.md#estimates-used-throughout), plus $\sum_{i\ge2}\log i/(i(i-1))<4$. Each untagged position in $J$ contributes at least $\log(K_q/2)>C\ell-1$.

Retain and protect a long row whenever fewer than $10^{-5}K_q$ tagged sites in $J$ have both neighbours outside the protected set. Repeat, taking the least eligible prime each time. Let $W$ be the sum of $K_q$ over added rows.

### Counting runs of adjacent positions

With exceptions of total weight below $N/L^{100}$, each long row has at least $5\cdot10^{-5}K_q$ sites in $J$ whose **right** neighbour has no ordinary row. This is a narrower marker interval than in [the earlier argument](../notes/sparse.md#a-supply-of-sites-whose-right-neighbors-lie-outside-all-prime-rows). For a block $k\le K_q<1.1k$ starting at $k\ge R$ consider $.56k<j\le .74k$. These positions lie in $J$. For integer $v$ mark every such $j$ with $vj=-1\bmod r$, once per prime

```math
N^{.4992}<r\le N^{.4998}.
```

A prime in this band exceeds $k\le N^{.499}$. For each $r$ the count is zero or one, with period mean equal to the number of indices divided by $r$. The means sum to between $.00018k$ and $.01k$. For example partial summation of $\vartheta(z)=z+O(z/(2\log z))$ with absolute error as in [G23](../g23/abundance/supports.md) gives the prime reciprocal sum within $10/L$ of $\log(.4998/.4992)$. The number of indices is between $.18k-1$ and $.18k+1$.

Subtract the means and sum to give a function $f(v)$. Its nonzero frequencies are distinct reduced fractions after combining each period, with circular spacing at least $N^{-.9996}$. The sum of squares of the coefficients is below $.01k$ by the variance of each indicator and Parseval. Expanding the square gives

```math
\sum_{1\le v\le N/k}|f(v)|^2
                  \le .01k(N/k+10N^{.9996}L).
```

Indeed the geometric sum for two different frequencies is bounded by the reciprocal of twice their circular distance. Order the frequencies in each direction around a fixed one, sum the resulting harmonic bound and use $2|ab|\le |a|^2+|b|^2$. Thus rows with $|f(q)|>.00004 k$ have total weight below $10^{12}(N/k+N^{.9996}L)$ per block, below $N/L^{100}$ summed over fewer than $20L$ blocks. Each index has at most two markers, and any marker excludes a prime above $N^{.501}$ on the right by the product size. This proves the assertion.

Now count runs of **added long sites alone** in $J$. The right ends just proved give at least $5\cdot10^{-5}(W-N/L^{100})$ runs. On insertion, a site already adjoining an earlier long site in $J$ cannot increase the count. Untagged and available sites cost at most $12\cdot10^{-6}W$ runs. Contacts with shorter ordinary rows cost at most $10^{-6}W+N/L^{20}$ by [the first count and the large-row bound](Many.md), using $1/(10\ell^6)<10^{-6}$. Contacts with power rows cost at most $2N^{.76}$. Boundary effects at the two ends of $J$ cost at most two throughout. Comparing gives $W<N/L^{18}$. In particular the iteration cannot absorb a large part of the cap.

### Reserving simultaneous deletions

In all long rows left over, mark sites independently with fair coins and keep available tagged sites marked while both neighbours are unmarked. These sites cannot be adjacent. On a single row the trials are independent because the prime exceeds two. Each succeeds with probability $1/8$, so there is a choice leaving $K_q/10^7$ or more at every row, by the elementary binomial lower tail and $N\exp(-R/10^8)<1$. This exceeds $L^{-5}K_q$. Thus the [adjustable-set lemma of G9](../notes/effective.md#an-adjustable-set-on-a-large-prime-row) gives every inverse subset residue on the surviving sites of each such row. Their neighbours avoid all protected rows. The decision procedure needs existence, so there is no search over the coin outcomes.

## Medium rows

For $A_0\le K_q<R$ test all even indices $.38K_q<j\le .96K_q$ whose two neighbouring sites avoid every row with $K_r<R$, all retained long rows and all power rows. Retain the row if inverse subset sums on these indices fail to cover the field modulo $q$. The test uses only integer comparisons and addition of residues.

Write $K=K_q$. It is enough that at most $K/\ell^6$ indices be blocked. Use the first, undilated construction of [G23](../g23/signs/medium.md#the-full-claim), with $100\ell\le t\le\ell^2,\ d_0=1$. It gives indices $rh$ with $200L<r\le218L$ prime, $.45t<h\le t$, whose inverse sums cover every residue after up to $L/\ell$ arbitrary erasures. This is the part before counting dilations. Its argument uses the size of the modulus only through $218L<q\le N$ and $q>t$, both true here. The upper restriction on $K$ in that reference concerns its subsequent dilation count.

Put $X=K/(455Lt)>\ell/455$. Use **all** integers $.962X<\lambda\le X$ and multiply the indices by $2\lambda$, a unit modulo $q$. They are even and in the tested interval, since $.962\cdot180/455>.38$ and $436/455<.96$. There are at least $.03X$ choices. A blocked index can occur for at most $2Ct$ choices because it is below $R<L^{2C}$, hence has at most $2C$ prime divisors above $200L$, and $h\le t$ determines the remaining factor once $r$ is known. If all trials failed, the number blocked would exceed

```math
.03X(L/\ell)/(2Ct)>K/\ell^6 .
```

The first count in [Many](Many.md) handles contacts with ordinary rows shorter than $R$ except for total weight below $N/L^{20}$. Every remaining failure has more than $K/(2\ell^6)$ contacts with retained long or power rows. Summing incidences gives total retained medium weight below $N/L^{20}+4\ell^6(W+N^{.76})<N/L^{16}$.

## Rows just above the cutoff

For $K_0\le K_q<A_0$ repeat the even-index test, now avoiding every ordinary row shorter than $A_0$ and the retained medium, long and power rows. Again retain precisely the failures. By [the fixed support of G23](../g23/abundance/supports.md#the-support-at-the-upper-threshold), except at at most $N/L^{90}$ primes there is a set in $(.45x,x]$ giving every inverse subset residue after $\lfloor\ell^{18}\rfloor$ erasures. This applies because $A_0<s^{19}$. Multiply by any even integer in $(.86K_q/x,.95K_q/x]$, which exists by $K_q\ge100x$. The sites fall strictly within the tested band. Therefore at most $2\ell^{15}$ blocked indices suffice for success. By [the second count](Many.md), the weight failing from excessive contacts with shorter rows alone is below $N/L^{20}$, using the threshold $\ell^{15}$. For all other nonexceptional failures charge at least one incidence with a retained longer row or a power row. Their total weight, including both exceptions, is below

```math
A_0N/L^{90}+N/L^{20}+2A_0(N/L^{16}+W+N^{.76})<N/L^{13}.
```

This proves the claimed total bound for the additional rows.

## Extension on the grid

Set every unassigned bit in $I$ to one. For each nonretained ordinary row, delete a subset of its available sites with inverse sum equal to that of the full row **inside $I$**, modulo its prime. Thus (1) holds. All deletions lie strictly between the endpoints. Long deletions are mutually nonadjacent and avoid all shorter rows as neighbours. Both other kinds use even sites, so cannot interfere with one another. In each case neighbours avoid all retained sites. Thus each deleted site has both neighbours selected. The remaining sites off retained rows are ones. This proves both directions and the asserted preservation of misses on the grid.
