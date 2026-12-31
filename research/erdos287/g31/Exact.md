# Exact sums and prescribed reduced denominators

**G31 paper theorem.** In the central interval, an entire grid of rational targets near one has exactly the same minimum number of missed pairs as one itself. Its spacing can be as small as $\exp(-(1/1.96+o(1))W)$. Even closer, one can demand that the reduced denominator be a prescribed product with log almost $W$, at the cost of comparing with a weaker optimization. We identify that optimization exactly. The comparison does not require the existence of any gap-free input. We do not decide whether the common minimum is positive for every remaining maximum.

Use the [window parameter $W=N/T$](Precision.md) and the [sparse return](Return.md) with the same $.15N\le m\le.35N$. All statements in this note use earlier paper results. In particular there is no numerical onset. Fix $A\ge1$ however large, and $0<\gamma<.9$. Take $\mathcal H,H,K_0=L\ell^2$ as in the return. The following sets of primes are chosen before any masks, costs or targets.

## Two sets of replaceable rows

There is a set $\mathcal F$ of short primes with $1.96T\le K_p<K_0$, and a larger set $\mathcal V\supseteq\mathcal F$ with $(1+\gamma)T\le K_p<K_0$. Each misses at most $O_{A,\gamma}(N/L^A)$ **sites** from the respective ranges of entire rows. On these rows prescribe a one at each endpoint in the row and at every position adjacent to another site of $H$. Call these the guards. Among masks respecting all guards the attainable values of

```math
\sum_{pj\in I} x_{pj} j^{-1}\pmod p
```

are the entire field on $\mathcal F$, and miss a fraction at most $\exp(-2Z_0)$ on $\mathcal V$, where $Z_0=\exp(.0001\ell/\log\ell)$. In particular, by prime counting

```math
\log \prod_{p\in\mathcal F}p=(1/1.96+o(1))W,\qquad
 \log \prod_{p\in\mathcal V}p=(1/(1+\gamma)+o(1))W .                \tag{E1}
```

Here are the details of the screen. In [the short contact estimate, (6) and its third use](../notes/sparse.md#three-uses-of-6), take $B=K_0$, and use saving exponent $A+8$. Lengths in question are at most $K_0$ and the cofactor of the neighbouring prime at most $K_0$. The bound removes total row weight $O_A(N/L^{A+8})$ for rows with at least $\ell^{12}/4$ such contacts at distinct sites. Rounding the block endpoints only enlarges the allowed cap to $2K_0$. The other sites of $H$ cost $O_A(N/L^{A+8})$, so discard every short row touching those sites, at cost at most twice this count times $K_0$. The remaining number of guards including endpoints is at most $\ell^{12}/4+2<\lfloor Z_0/100\rfloor-1$ eventually.

Use [the moving-window result](../g23/threshold/README.md#statement) with cap $L^3$. The window is $(m/p,N/p]$. Include the left endpoint if present and subtract its contribution from the desired residue. Delete the other guarded positions and translate by the sum of their prescribed contributions. Discard the exceptional rows for the full and near claims as applicable. They cost at most $2K_0N\exp(-Z_0/5)=O_A(N/L^{A+8})$ sites. Include the full rows among the near rows regardless of near exceptions. This proves the screen. For (E1), $T\ll L\ell$, so $N/K_0=o(W)$. Each lost prime accounts for $\gg T$ sites in $I$. The stronger savings just used therefore cost $o(W)$ in log, even if the requested $A$ was small.

## What to optimize

Choose any $\mathcal B\subseteq\mathcal V$, put $P=\prod_{p\in\mathcal B}p$, and remove those rows from the system. On the remaining rows select one mask per row, requiring

```math
P_0 R_r\in\mathbb Z
```

on every remaining row and selecting any endpoints there. One can impose any additional joint restriction on the remaining short bits. Count a missed pair only if both sites are still in the system and omitted. Write $d_{\mathcal B}$ for the minimum. It is $+\infty$ if infeasible. Take the corresponding restrictions on actual lists throughout. The statements also hold for arbitrary monotone costs of the miss set or for requiring a prescribed set of edges covered.

For a rational $y=n/P$ in $[.99,1.01]$, the remaining masks of every list with that mass pass this test. Hence $d_{\mathcal B}$ is a lower bound. In the reverse direction, suppose

```math
n\equiv (P/p)\sum x_{pj}j^{-1}\pmod p             \tag{E2}
```

is attainable with guards for every $p\in\mathcal B$. Take an optimizer on the remaining rows and a realizing mask for each of these congruences. Each contact with a replaced row is covered, even between two replaced rows. No new missed pair has been introduced in $H$. Condition (R) of [the return](Return.md) holds. It supplies an actual list attaining mass $n/P$, both endpoints and the optimum. For the ordinary count, the returned set of misses is exactly the optimizer's original set. All short bits surviving the projection and all chosen guarded short masks are retained simultaneously.

## Every target on the full grid, including one

If $\mathcal B\subseteq\mathcal F$, condition (E2) is automatic for **every** integer $n$. Thus for every $n/P\in[.99,1.01]$

```math
\boxed{\min_{R(x)=n/P}|U(x)|=d_{\mathcal B}
                  =\min_{R(x)=1}|U(x)|.}                           \tag{E3}
```

No coprimality of $n$ and $P$ is needed here. The equality includes all subsets $\mathcal B$ and simultaneous outside restrictions as stated. If the minimum is finite and $P\ge100$, the nearest different masses on either side with denominators dividing $P$ and that optimal cost are **exactly** $1\pm1/P$. These two have reduced denominator $P$.

For mass one, deleting all these rows leaves only primes $p>W/1.96$ and additional rows of total size $O_A(N/L^A)$. Both directions of (E3) matter. All interactions on the remaining rows have to be solved jointly. The earlier [sparse criterion](../notes/sparse.md#statement) retained ordinary rows up to a cofactor of about $100T_0$, where $T_0$ uses the initial segment rather than the moving window. For a comparison in the same units, partition $[1,y]$ into consecutive windows $(\alpha^{j+1}y,\alpha^j y]$. The rational count on the union is bounded above by the product of the counts. Integration gives $H_0(\ell)\le H_\alpha(\ell)/(1-\alpha)$. Also $H_\alpha\le H_0$. Thus $T_0\le T\le T_0/(1-\alpha)$, and the present cutoff is at most $1.96T_0/.65$. This is a smaller constant in the interacting band for a fixed interval. The earlier system could be selected before choosing the endpoints. Here the cutoff uses those endpoints. Nothing here gives a better order than the earlier exponential-time bound or a numerical extension of a verified interval.

## Almost the entire logarithmic range with a prescribed denominator

For any $\mathcal B\subseteq\mathcal V$ with $\log P\ge c W$, $c>0$ fixed, suppose $d_{\mathcal B}$ is finite. Now require the reduced denominator to be **exactly $P$**, so the mass is integral at every other prime. If desired impose

```math
R(x)\equiv1\bmod D,\qquad (D,P)=1,\quad
                     \log(P/D)\ge c' W
```

for a positive integer $D$ and fixed $c'>0$. One may take $D=1$. Restrict to the minimum $d_{\mathcal B}$ missed pairs. For each sign, the least strictly positive error at one satisfies

```math
\boxed{\log d_\pm(1)=-\log P+\log D+o(W).}         \tag{E4}
```

This notation for errors is separate from the minimum number $d_{\mathcal B}$ of missed pairs. In particular, when $D=1$ and $\mathcal B=\mathcal V$, the coefficient of $W$ can approach one by first fixing $\gamma$ small. The comparison is with the weaker problem outside these rows. For this larger band (E3) at one has not been proved.

Indeed any allowed numerator is $P+Dk$. Its nonzero error is at least $D/P$. At each member of $\mathcal B$ exclude residue zero as well as the failures of (E2). Each exclusion fraction is at most $\exp(-2Z_0)+1/p=o(1)$. On either side take $1\le\pm k\le\exp(\epsilon W)$, with $0<\epsilon<c'$ fixed. All corresponding masses lie in the allowed interval eventually. The [common numerator sieve](Precision.md#one-numerator-then-one-list) applies because the step is a unit at every prime in question, there are $O(W/\log W)$ of them, and all are at most $W$. It supplies a single $k$ per side satisfying everything. Apply the return argument for (E2). Letting $\epsilon$ decrease proves (E4). The same proof with $n$ in any one prescribed residue class modulo $D$ gives masses in every interval inside $[.99,1.01]$ of length at least $D\exp(\epsilon W)/P$, with that residue on the numerator. It does not place a numerator in a specific one-term progression.

There is a useful exact interpretation for a fixed $\mathcal B$. Consider **all** lists of mass in $[.99,1.01]$ with reduced denominator dividing $P$. The minimum number of misses is $d_{\mathcal B}$, since projection gives the lower bound for each such list and (E4) attains it. The minimum stays the same when restricted to either strict side near one, reduced denominator exactly $P$, with the above digits and tolerance $D\exp(\epsilon W)/P$ for each fixed $\epsilon>0$. In contrast, below $1/P$ in absolute error the only possible mass with denominator dividing $P$ is one. These comparisons do not establish that the two optima differ.

## Family and distance from exact words

Let $N=30^j,\ m=N/5$ for large $j$. The endpoints divide $P_0$. Indeed every prime power in either is at most $5^j<N^{.58}$. Thus the all-empty mask on $H$ passes (R) at one, and all the minima with no additional restrictions are finite. Let $G(m,N)$ be the true exact minimum. With $\mathcal B=\mathcal F$, (E3) supplies an actual list of mass $1-1/P$ and another of mass $1+1/P$ each with exactly $G(m,N)$ misses. The lists and a list at one can use the very same set of missed pairs. To see this choose a single optimizing mask on the remaining rows and use it in all three returns. The family is nonempty even if the no-gap question has a positive answer at all these maxima.

Every list of reduced denominator $P$ in this result differs from **every** list of mass one on at least $|\mathcal B|$ sites. For each $p\in\mathcal B$, its selected cofactor sum is nonzero modulo $p$, whereas the exact list has zero there. The rows are disjoint. Even comparing with a list starting at a different minimum works by extending both by zeros down to 2 with the same upper bound $N$. By prime counting $|\mathcal F|=(1/1.96+o(1))W/L$. This shows why the minimum number and even location of the missed pairs, together with a very small mass error, need not produce a list close in its bits to an exact one.

## What is still missing

Outside a negligible exceptional population the primes with $K_p\le(1-\gamma)T$ permit only the empty mask at one, by the first part of [the moving-window result](../g23/threshold/README.md#statement). Their exceptions cost $N^{1-\gamma+o(1)}K_0=O_{A,\gamma}(N/L^A)$ sites. The compulsory empty rows are **still present as fixed zeros**. They can touch each other or force ones on remaining rows. The main free interval has $(1-\gamma)T<K_p<1.96T$, apart from the exceptional rows. The empty choice may be impossible at an endpoint. The transition range, contacts and exceptions are precisely where this argument leaves actual decisions. The estimates are eventual. They do not give the required prime contact, or any new bound on the first possible counterexample.
