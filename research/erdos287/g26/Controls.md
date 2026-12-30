# G26 · Exact finite controls

None of the 16,369 endpoint-preserving sets with $2\le m<M\le15$ is both an exact sum of one and a cover. There are five exact sums and 2,553 covers. These small cases test the identities used in the [setup](README.md). They give **no evidence of a new excluded interval**. In particular the tensor supported on the intersection is zero here, so the checks cannot measure its value on a hypothetical counterexample.

## Replay

Run `python3 -IB g26/check.py --arithmetic-only` from the project directory. This compares the [enumeration](controls.py) with [its recorded output](controls.txt) and repeats the separate [stress tests](stress.py). The checker uses integers and rational numbers and fails if assertions are disabled. The original G23 and G25 inputs are pinned by SHA-256 in the code and output.

## Opposing controls

Write $B=[m,M]\setminus S$, let $D$ be the absolute resultant of $P(x)=\prod_{b\in B}(x+b)$ and $P(x+1)$, and let $V=\prod_{a<b\in B}(b-a)^2$. An empty product is one. At $[2,6]$ the common multiple $L$ is 60.

| Selected denominators | Mass | Missed pairs | $D$ | $D/V$ | Partial weights $u_0,u_1,u_2$ | Joint gcd $g$ | Difference product $d$ |
|---|---|---|---|---|---|---|---|
| 2, 3, 6 | 1 | 4 and 5 | 0 | 0 | 30, 0, 30 | 30 | 54,000 |
| 2, 4, 6 | $11/12$ | none | 3 | $3/4$ | 10, 15, 30 | 5 | 1,500 |

The first case is exact despite a defect. The second covers every pair and has exponent 55, which agrees with 60 modulo 5. Thus the precise coverage indicator alone and the single congruence alone each lose information.

## What the enumeration checks

Each of 91 intervals contributes every one of its $2^{M-m-1}$ interior masks exactly once. The counts sum to $2^{14}-1-14=16,369$. The [output](controls.txt) lists all five exact sets. Exactly 3,688 masks miss just one adjacent pair, counting all masses. This gives finite controls only. G23's central-span projection does not follow from these counts.

**B.** For all 4,096 distinct omitted sets, the checker builds the shifted and unshifted polynomial coefficient vectors and the Sylvester matrix. Integer elimination with exact divisions verifies
$$
|\det|=\prod_{a<b\in B}((b-a)^2-1)=D.
$$
The program compares $D\ne0$ with the gaps and checks $P'(0)/P(0)$ against the full interval mass minus the selected mass. For each $p\in\{2,3,5,7,11,13,17\}$ it eliminates independently over the residue field. The rank loss matches the size of the **multiset** intersection of $B$ and $B+1$ modulo $p$, with multiplicities counted by minima. Also $p^{\text{loss}}\mid D$, including the trivial case of zero determinant. When $D\ne0$, a separate determinant of the matrix with entries $1/(1+a-b)$, after clearing the rows, gives $V/D$. The degree-zero case uses determinant one.

**C.** Set $L=\operatorname{lcm}(1,\ldots,M)$, $u_i=\sum_{s\in S,\ s\equiv i\bmod3} L/s$, $g_i=\gcd(L,u_i)$, $g=\gcd(g_0,g_1,g_2)$, $h_{ij}=\gcd(L,u_i-u_j)$ and $d=\prod_{i<j}h_{ij}$. On 15,534 of the 16,369 masks $g>1$, and on 16,366 masks $d>g^3$. Neither statistic conditions on a solution. The checker also compares $L/g$ with the least common multiple of the three reduced partial denominators.

On exact sums the following useful arithmetic checks apply. Each pair of $g_i$ has gcd $g$ because $u_0+u_1+u_2=L$. The same holds for each pair of the three $h_{ij}$. Indeed, two congruent differences to zero modulo a prime power dividing $L$ force all three partial weights equal modulo it. Away from 3 their sum forces all three to vanish. At 3, both $u_1,u_2$ already contain the full power dividing $L$, and the sum supplies the same for $u_0$. Thus
$$
X=\prod_i(g_i/g),\qquad Y=d/g^3
$$
each divide $L/g$ by pairwise coprimality. If a prime power divides both products, work modulo it with the reduced weights $u_i/g$. One weight is zero and two are equal. If the equality involves that zero, all three vanish modulo the prime, contrary to primitivity. Otherwise the two equal weights are units modulo the prime and their sum vanishes modulo the prime power. The power therefore divides 2. It follows that $\gcd(X,Y)\mid2$ and $XY\mid 2L/g$. These checks concern arithmetic of entries. A comparison of tensor values needs further work.

**D.** A two-state recursion constructs the generating polynomial by recording which sets end with inclusion or omission. Both endpoints are compulsory and two consecutive omissions are forbidden. Each monomial retains its entire selected mask and integer exponent $W=\sum_i u_i$. The resulting dictionary equals direct enumeration in every interval. Discarding the mask would remove 112 terms beyond the first per distinct exponent, summed within intervals. This counts excess terms, not unordered pairs.

On the 2,553 covers, addition of the three partial weights by base-$p$ digits and carries recovers the residues at every $p^j\le M$. Among 22,042 individual tests, 4,255 agree with the target exponent $L$ modulo that single power despite $W\ne L$. No cover here passes the conjunction of all first digits, nor the conjunction of all full powers. Agreement at all full powers is equivalent to $L\mid W$ and still requires a separate argument about the quotient in general.

## Historical checks

An independent recursion enumerates the omitted sets whose mass is the excess of the full interval above one. It orders sites by largest prime power, uses a prefix bound on available mass and requires the remaining deficit to lie on the grid generated by that prefix. Each returned complement is checked by exact fractions. This reproduces all four count lines of [the G23 reference counts](examples.txt), including the number of inclusion-minimal missed patterns and the additional residue-class control. The endpoints are optional in those original totals.

| Interval | Exact sets | Both endpoints | Minimum missed pairs over all sets | Distinct $g$ | Distinct $d$ |
|---|---:|---:|---:|---:|---:|
| 2–6 | 1 | 1 | 1 | 1 | 1 |
| 6–30 | 2 | 1 | 7 | 1 | 2 |
| 18–108 | 385 | 57 | 20 | 10 | 24 |
| 20–115 | 485 | 479 | 20 | 7 | 51 |

For the [G25 control](../separate-rows/Control.md) the checker reads the 354 distinct [terms](../evidence/g25/list.txt), independently verifies both local pairs and the reciprocal sum, and checks that $31q$ and $31q+1=20e$ are absent. The list starts at 2. It misses 391742919235133538586769978639569 adjacent pairs, counting each gap of length $k$ with weight $\max(k-2,0)$. This count is also checked from the span and the number of unit steps. No complement or interval-sized common multiple is materialised. The selected-term common multiple suffices for the homogeneous divisibility checks in C. Scaling it by a factor $c$ multiplies $g$ by $c$ and $d$ by $c^3$, preserving $X,Y$ and $L/g$. G25 tests the gap between local and global coverage at one small maximum relative to the unresolved ranges.
