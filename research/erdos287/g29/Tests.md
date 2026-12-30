# What failed, and which information survived

[Theorem](Theorem.md) · [Exact computations](controls/test.txt) · [Other contacts](controls/extra.txt)

A list covers its span if it meets every consecutive pair of integers there. We write $m$ for the first denominator and $M$ for the last. A zero marks an omitted denominator and a one marks a selected denominator. A contact is an adjacent pair of sites on two specified rows. The following controls illustrate why a modular obstruction at fixed endpoints can disappear when the start changes.

## A. Two demands at one prime

Following the [second G28 example](../g28/d/Boundary.md), let $p=1129$, $e$ a positive multiple of six, $u=p^{e/2}$, $t=u^2$, $M=(3u+1)(6u+3)\ge2^{17000}$. Prescribe zeros at $8t-1,18t-1$. Covering their four incident pairs requires $8t,18t$ and $8t-2,18t-2$. On the row at $t$, a mask is a set of cofactor indices with inverse sum zero modulo $p$. At $e=1680,1728$, [test.py](controls/test.py) checks all possible first cofactor values as $m$ varies over $13533M<100000m$ and $m\le\lceil10M/27\rceil$. The table counts the admissible masks in this range. At $m=M/3$ the first available cofactor is 7. The last cofactor is 18.

| First available cofactor | No demand | Require 8 | Require 18 | Require both |
|---:|---:|---:|---:|---:|
| 3 | 56 | 22 | 28 | 11 |
| 4 | 29 | 10 | 16 | 6 |
| 5 | 17 | 6 | 9 | 3 |
| 6 | 9 | 2 | 4 | 1 |
| 7 | 4 | 1 | 1 | 0 |

Each entry counts whole masks. Ignoring a demand means releasing that zero and its associated coverage condition. This is a necessary test on one row. It omits the requirement to select an endpoint if the endpoint itself lies on the row. At $m=M/3$ the last line forbids both demands. Releasing either one destroys the contradiction. Combining the two separate witnesses would be invalid.

### Moving the start defeats this conflict even at exact mass

For the whole displayed $1129$ family choose $m=6t$. The unique serving mask at this cut is

$$
                  A=\{6,8,9,10,14,16,17,18\}.
$$

It includes the minimum. [earlyMask](lean/G29Audit.lean) checks the inverse test after clearing by $18!$. We obtain **one exact list respecting both zeros and all four adjoining ones** by [G28's written return theorem](../g28/d/Return.md). Here are the compatibility details.

We have $3<M/m<4$, so the central log condition holds. The maximum and both exterior neighbours divide $Q=\operatorname{lcm}(1,\ldots,\lfloor\sqrt M\rfloor)$. Indeed $u\equiv1\bmod 8,9$, the odd parts of $2u\pm1$ are coprime to one another, as are those of $3u\pm1$. The exterior sites are $2(2u-1)(2u+1)$ and $2(3u-1)(3u+1)$, with total powers of two equal to 2 and 16. The factors in parentheses are below $\sqrt M$. In $M=3(3u+1)(2u+1)$ the latter two factors are coprime and the full power of 3 is 9. The four marked neighbours and zeros off the row, and $M$, are units at 1129.

The $t$-row has no higher multiple of the base in its cofactors. Descend through all lower powers $d=p^i>\sqrt M$ of the same base. With $k=\lfloor M/d\rfloor\ge18p$, the $p$ consecutive indices $k-p,\ldots,k-1$ are in range. Use one unit index for the needed nonzero inverse residue, or none for zero. This cancels each next digit. The new sites avoid the pins. In particular $m=6t$ is already selected at the top and has a cofactor divisible by $p$ at every lower level. Mark the top row and use four individual off-row pins for the zeros and exterior ones. Other short rows at different bases may be empty since none of their sites is a required one. This provides the required single selection at each smallest specified power. The return theorem realizes the pins at exact mass. It allows misses elsewhere. This earlier start is slightly **below** $M/3$.

## B. What the mass inequalities decide

There is also a surviving **cover** for the relaxation keeping only the top row and the indicated sites at $m=6t$. The prescribed ones number 11 and there are seven prescribed zeros, no two adjacent. Begin with the lighter of the two alternating words. Add the required ones and the neighbours of prescribed zeros. Remove the prescribed zeros. Every pair still has a one. With $h=\log(M/m)$, the mass of this cover is at most

$$
                    h/2+26/m<1.
$$

Filling all its unmarked positions leaves mass at least $h-7/m>1$. Both comparisons use the same fixed bits. Thus even the two inequalities with the cost of covering every intervening pair cannot refute this projection. This word has no guarantee at other prime rows. The exact list above has no guarantee of covering other pairs. **These witnesses cannot be spliced.** The [full G28 test](../g28/Repair.md) retains additional rows and could still exclude this case.

In the five intervals of [the theorem](Theorem.md), a weaker necessary test already fails. Keep one choice of the prescribed bits, require reciprocal mass on the square-root grid for the relevant whole rows, and require the minimum and maximum available masses to bracket one. The grid consists of multiples of $1/Q$ for $Q=\operatorname{lcm}(1,\ldots,\lfloor\sqrt M\rfloor)$. In the G24 case the relevant primes exceed $\sqrt M$ and $M/H_0$, where $H_0=5\cdot10^{11}\log M(\log\log M)^6$, since the rows have at most 14,560 sites. The grid condition here is exactly the modular condition used by [the complementary test](Theorem.md). In the binary case, the entire row at the least power of two above $\sqrt M$ has to have mass on the grid. If $2X_n$ occurs it is the unique term of highest 2-adic valuation there. After excluding it, $X_n$ is likewise impossible. The ordinary prime $X_n-1$ has at most two sites. The corresponding G28 test retains each of these rows. Extending the upper word only at free sites keeps both zeros. A start before the pair violates coverage and a start after it violates the upper mass inequality. A start on either zero is impossible. This is an infeasibility proof using only necessary conditions. The lower mass inequality is redundant for these particular contradictions.

## C. What can actually occur

Consider a small conflict from [the exact enumeration](controls/test.py). At $p=1879$ the primes $8p-1=15031$ and $12p+1=22549$ are forced absent for $13p\le M<14p$. For any exact sum the first term lies below $8p-1$, since the reciprocal sum from $8p$ through $14p-1$ is less than one. Covering would force 8 and 12 on that common row. There are respectively one and two individual masks and none together. Removing cofactor 1 does not change the impossibility. At the first attempted lifts $e=1564,1608$ above the [historical endpoints](Theorem.md#historical-comparison-with-g23-g24-and-g27) $R$ and $12220d$, respectively, both prime hypotheses fail. The respective pairs of small divisors are $(23,7)$ and $(7,13)$. This defeats those lifts only. A composite could be forbidden for another reason. No statement about all exponents or all composite neighbours follows.

[extra.py](controls/extra.py) checks the [G27 contacts](controls/links.txt) beyond $R$ through $\lfloor2.71828at\rfloor$, for a contact $at,at+1$ with $t=p^e$. Split wherever $\lfloor M/t\rfloor$ or $\lfloor13533M/(100000t)\rfloor$ changes. On every one of 168 pieces for links 31–38 some zero-residue choice above the lower cut selects $a$. We used only this necessary modular test, ignoring any further endpoint requirement and the other rows. Reusing this cut alone supplies no additional segment there.

The [binary argument](../middle-range/README.md#three-further-closed-intervals-for-exact-sums) was already present in G23. The changes relative to G23 and G24 [described here](Theorem.md) use a sharper span constant, a further certified exponent, the actual G24 contacts and larger individual caps. No distribution of prime pairs is assumed. The [survey](controls/caps.txt) records unsuccessful as well as successful numerical attempts. Each line gives $K$, the difference between the bit lengths of $\lfloor C/d\rfloor^3$ and $P$, then the success flags for $p,d,r,s$ in that order. The size comparison is diagnostic. Only the verified divisibility and size tests certify an omission. Restricting a certificate to the corresponding contact and allowing $M$ to vary proved more effective here than keeping one common row length. This bypasses the need to realize a growing number of fixed patterns in one span. It leaves the problem of finding even one obstruction at **every** scale untouched.
