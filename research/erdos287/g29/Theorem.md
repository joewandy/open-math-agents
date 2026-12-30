# G29 · Five intervals with forced internal gaps

[Overview and replay](README.md) · [Lean statement](lean/G29Audit.lean) · [Late starts](Flexibility.md) · [Negative results](Tests.md)

Let $1<n_1<\cdots<n_k=M$ be integers with $\sum_i 1/n_i=1$. Define

$$
 d=1+2675\cdot2^{17000}\operatorname{lcm}(1,\ldots,320),\quad
 X_n=2^n,\quad U_n=\lfloor2718281828X_n/10^9\rfloor.
$$

**There is an $i$ with $n_{i+1}-n_i\ge3$** if either condition holds.

* $6170d<M<14561d$.
* $X_n\le M\le U_n$ for $n\in\{19937,21701,23209,44497\}$.

The [Lean proof](lean/G29Audit.lean) identifies a specific pair of consecutive missing integers inside the span. It applies at every start. Separately, a [written argument](Flexibility.md) gives many maxima in these intervals for which an exact sum **does** exist, even one with first denominator at least $M/3$. Any such sum still has the gap.

Here an exact sum means the list above. A cover selects at least one member of every consecutive pair of integers from its first to its last term. A missed pair inside that span implies a gap of at least three between consecutive list entries. A maximum is flexible if some exact sum ending there starts at or above $M/3$. Each claim about a particular list uses only the choices in that list.

## Historical comparison with G23, G24 and G27

The counts below measure overlap with **specific earlier results of this project**. [Later external certificates](README.md#comparison-with-other-certificates) cover the entire wide band and some of the binary intervals. The percentages below have a historical denominator.

Use the [G27 endpoint](../g27/README.md)

$$
 R=29\cdot1066001^{849}-1.
$$

The [G24 band](../new-ranges/Contacts.md#four-actual-primes-in-the-middle) included both endpoints. Split around it as follows.

| Part of the wider band | Number of distinct integers | Comparison |
|---|---:|---|
| $6170d<M<12196d$ | $6026d-1$ | Below the G24 band, above $R$ |
| $12196d\le M\le12220d$ | $24d+1$ | Previously included |
| $12220d<M<14561d$ | $2341d-1$ | Above the G24 band |
| Total outside the old band | $8367d-2$ | Out of $8391d-1$ in the wider band |

The lower part has $6026d-1$ of the $12196d-R-1$ integers satisfying $R<M<12196d$. This proportion lies strictly between **49.409% and 49.410%**. More than **49.19%** of the same denominator have both the gap guarantee and the written flexibility guarantee. These percentages include unattainable maxima in the denominator.

The four closed intervals $[X_n,U_n]$ lie above $14561d$. Count their contributions to this comparison as follows.

* For $n=19937,21701,23209$, [G23 already proved](../middle-range/README.md#three-further-closed-intervals-for-exact-sums) the part through $V_n=\lfloor2718X_n/1000\rfloor$. Count only the $U_n-V_n$ integers above that endpoint.
* For $n=44497$ count all $U_n-X_n+1$ integers.

All six pieces outside these earlier G23 and G24 bands are disjoint. Thus the total added relative to these range results is $8367d-2+\sum_{n\in\{19937,21701,23209\}}(U_n-V_n)+U_{44497}-X_{44497}+1$, where the sum is over the three listed indices. This is a comparison with the stated interval theorems. Other earlier tests may also exclude individual maxima or endpoint pairs.

The theorem says nothing about $R<M\le6170d$ or about the gaps between the five intervals. G29 alone gives no increase to the continuous endpoint $R$. No proportion claim is made for all scales or for the set of attainable maxima as denominator.

## Why the large band works

Take one exact sum with maximum $M$. If $z,z+1$ are impossible in this list and

$$
              z+1\le M\le 2.718281828(z+1),
$$

the list must start before $z$. Otherwise all its terms lie in $(z+1,M]$, with reciprocal sum at most $\log(M/(z+1))<1$. Since the list ends at $M$, this gives an internal missed pair. At equality $M=z+1$ a list is impossible. The proof works for arbitrary starts and never assumes a particular lower cut. See [from_pair and orderedGap](lean/G29Band.lean).

Use the actual four primes of G24, satisfying

$$
       6171p=6170d+1,\qquad 10621d=10620r+1,\qquad 11187s=11186r+1.
$$

The earlier construction made all four rows short at one common height. Its [separate arithmetic tests](../new-ranges/Contacts.md#four-actual-primes-in-the-middle) already succeeded at cap 12,243. We certify **each row individually**, use only the rows needed at a given $M$ and keep the entire range on which a given pair works. There are two sources of improvement over G24. Lowering the left endpoint already works at the old cap. Raising the cap extends the right endpoint.

| Left member $z$ | Right member | Sufficient interval for a missed pair |
|---|---|---|
| $6170d$ | $6171p$ | $6170d<M<14561p$ |
| $10620r$ | $10621d$ | $10620r<M<14561d$ |
| $11186r$ | $11187s$ | $11186r<M<14557s$ |

The first two intervals overlap since $10621d<14561p$. Their union suffices. The last interval lies inside that overlap, so every list ending there misses at least three disjoint specified pairs. A single long gap might contain more than one. [G29Rows](lean/G29Rows.lean) proves the primalities and exclusions at row lengths 14,560 for $p,d,r$ and 14,556 for $s$. [G29Band](lean/G29Band.lean) checks the numerical overlap, span inequalities and the three distinct pairs.

### Certificate for an entire row

This is [G24's complementary test](lean/Complement.lean). For a row prime $q$, take $M<(K+1)q$. The selected multiples $jq$ determine a single subset $J\subseteq[1,K]$. Put

$$
 D=\operatorname{lcm}(1,\ldots,K),\quad E=\operatorname{lcm}(1,\ldots,\lfloor K/2\rfloor),\quad
 P=D/E,\quad C=\sum_{j=1}^K D/j,\quad H=\lfloor C/q\rfloor.
$$

Multiply the exact sum by $qD$. Terms off the row have denominators coprime to $q$, so reducing modulo $q$ leaves just the sum of the row weights. This gives $\sum_{j\in J}D/j=qa$ with $0\le a\le H$. For different $i,j$, their greatest common divisor divides $E$ and their least common multiple divides $D$. Hence $P\mid(D/i)(D/j)$. Multiply the selected and unselected sums to get $P\mid qa(C-qa)$. This complement uses every cofactor through the cap, even if its position is outside the actual span.

With $0<P<q$, choose integers $u\ge0,v>0$ satisfying

$$
                P\mid uC+vq,\qquad H(Hu+v)<P .
$$

Since $q$ is prime, it is coprime to $P$. Thus $P\mid a(C-qa)$. Subtracting $ua(C-qa)$ from $a(uC+vq)$ and cancelling $q$ gives $P\mid a(au+v)$. Size forces $a=0$, so all multiples are absent. The [generator](controls/emit.py) uses [Euclidean remainders](controls/caps.py) to find certificates. Lean checks the integers, clearers and inequalities independently. A failed search for such a certificate is inconclusive. In particular the [cap survey](controls/caps.txt) fails for $s$ at 14,560. We make no maximality claim.

## Binary intervals

The [two binary levels in G23](../middle-range/README.md#three-further-closed-intervals-for-exact-sums) work whenever $n\ge4$, $2^n-1$ is prime and $X_n\le M\le U_n$. Below $3X_n$, the only possible multiple of $2^{n+1}$ is $2X_n$, impossible by clearing at 2. This leaves $X_n$ alone on the next row, also impossible. Since $M<3(X_n-1)$, only cofactors 1 and 2 could occur for the prime $X_n-1>4$. Clearing with 2 gives nonempty sums 1, 2 or 3, each below the prime. Use the same span inequality at $z=X_n-1$. At $n=3$ the proposed two-cofactor argument breaks at $M=21$. We require $n\ge4$.

[Lucas–Lehmer certificates](lean/G29Prime.lean) supply all four primes. The last uses six intermediate reductions. No infinitude assumption enters. [Gap287.G29.result](lean/G29Audit.lean) proves the ordered-list conclusion on the union. Its placement and share statements check the integer comparisons. The [Lean definition of $d$](lean/G29Rows.lean) uses G24's literal multiplier, independently compared with the least common multiple by [audit.py](controls/audit.py).
