# The sign of the G40 comparison at the larger maximum

Put $r=2^{2^{8200}}$, $N=42\cdot30^r$, $l=83N/250$. For the actual two bounds in [G40 Starts](../../g40/Starts.md), the [G41 estimate](../Theorem.md) with the [review corrections](../Review.md) implies

```math
T>U+.0065N.                                  \tag{17}
```

Here $T$ is the earliest start consistent with coverage on the retained rows and $U$ is the last start with enough mass on the grid, even without coverage. The letter $T$ in (17) is unrelated to the weighted mean in the analytic proof. In particular this puts the prescribed maximum in **the first case** of G40. No search over the masks and no correction to unit mass are needed.

Write $L=\log N,\ h=\lfloor N^{.501}\rfloor,\ P=\operatorname{lcm}(1,\ldots,h)$. The reference endpoints are outside the rows, since all prime powers in either endpoint are below $\sqrt N$. In particular $N\mid P$. The mass test has a candidate even without the G28 existence theorem. The selection $\{2,3,6,N\}$ has mass $1+1/N$ on the grid. For any candidate $m>1$,

```math
1\le\sum_{i=m}^N 1/i\le\log(N/(m-1)),
 \qquad 2718(m-1)<1000N.
```

The last inequality holds for $m=1$ too. This gives the bound on $U$.

Use a single sample point and the actual primes from the G41 proof. We have

```math
29970N<80001z,\qquad z+1\le N,\qquad p\mid z,\quad q\mid z+1 .
```

For either of these primes $p'$ we have $p'>N/L^{1/8}>N^{.99}>h$ and

```math
N/p'<L^{1/8}<L<K_0 .
```

The last comparison is the explicit grid threshold of [G40 Core](../../g40/Core.md#what-the-test-preserves). Thus both sites are in the retained set in $[l,N]$, even if every optional row is deleted. The grid multiplier has no prime divisor above $h$. For any legal choice $Y$ of masks, $P\sum_{i\in Y}1/i$ is an integer by summing the row conditions. The [rational exclusion](../../g38/lean/G38Defect.lean) would force $p'\mid P$ if the corresponding site were selected, since $m'!\,m'<p'$ for $m'=\lfloor N/p'\rfloor$. Thus both sites are missing in **every** such choice. They remain missing if the masks are relaxed to all integral grid subsets on just these retained rows.

It follows immediately from the definition of $t(Y)$ that $t(Y)\ge z+2$ for every trial. Taking its minimum yields $T\ge z+2$, hence

```math
T-U>\left(\frac{29970}{80001}-\frac{1000}{2718}\right)N+1>.0065N.
```

This compares two separately optimized quantities by inequalities valid on their entire domains. It does not combine the selections attaining them. At a fixed start of $9N/25$ this also answers the three-way question in [Assigned](../../g40/Assigned.md) by its first alternative, a common pair of dead sites. There is no inference to the smaller assignment with 434.

## What is checked in Lean

[G41Compare](G41Compare.lean) imports the actual definitions of both extrema from G40. **candidate** proves nonemptiness when $6<N\mid P$. **upper** derives the harmonic estimate without assuming equality of the sum. **dead** and **lower** use the actual prime-divisibility and row conditions. **compare** extracts the prime multiples from one separated argument with sharper location. **fromMoments** proves (17) from the same six inequalities and geometry used to prove the gap, plus the size and row hypotheses below.

* **Rows** requires $2\le l,\ P>0,\ P\mid\prod_{j=1}^h j$, grid integrality of every permitted mask, and retention of the sites in the interval with a prime $p>h,\ \lfloor N/p\rfloor<K$. Here $K=K_0$ is integral. For integral $K$ the last inequality is equivalent to $N/p<K$ over the reals.
* **ShortHits** associates to each occupied group at the argument a prime satisfying these last two size tests, the good-prime bounds and the actual label equation. The proof of (17) needs no previously assumed inequality between the two extrema. The reference inequality $100l\le37N$ is enough.
* The verification does not establish the analytic estimates, choose the sieve data, or instantiate the threshold and the arithmetic constants at the assigned tower. These substitutions are made in the paper argument above.

See the [combined Lean replay](../LEAN.md).
