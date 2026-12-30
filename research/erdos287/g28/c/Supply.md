# C · What composite neighbours can force

A neighbouring multiple can force a joint low choice. A proof that enough of these contacts occur at each specified remaining maximum is missing.

## The one-contact argument

Take $t=p^e\le M<pt$ and $s=q^f\le M<qs$ at distinct primes. Suppose $z=at,\ z\pm1=cs$ lie between $\lceil10M/27\rceil$ and $M$, inclusive. Work on the whole rows through $M$. If the $s$-row cannot select $c$, a cover must select $a$ on the $t$-row. If every mask there with $a$ uses some $jt\le13533M/100000$, the coverage span bound fails. The same proof works with the actual compulsory endpoint included in each test. Indeed $1\le\sum_{m\le n\le M}1/n\le\log(M/(m-1))$, so $m-1\le M/\mathrm e<10M/27$. The [mass inequality](../proof/G28Mass.lean) completes the contradiction.

The [controls](checked.txt) take $K=16,\ M=Kp,\ a=11$. In both, the cofactor 16 alone survives the cut in the sense that an anchored high mask exists. Including cofactor 11 forces at least one of 1,2. The unanchored patterns serving 11 permit each nonempty subset of 1,2. The opposite row has only its empty mask.

| $p$ | Consecutive sites | Opposite factorisation | Example high mask with 16 |
|---:|---|---|---|
| 1487 | 16357,16358 | $11p+1=2\cdot8179$ | 5,6,7,10,13,16 |
| 1543 | 16972,16973 | $11p-1=4\cdot4243$ | 4,6,7,8,10,14,16 |

The [search order](contacts.py) returns the first qualifying instance per sign with other cofactor 2 through 8. The examples test the logic at already covered small maxima. They establish no prevalence at larger exponents.

There is a second arithmetic check. Put $D=\operatorname{lcm}(1,\ldots,K)$, $W=\sum D/j$, and write a selected nonempty row weight as $hp$, $1\le h\le H_0=\lfloor W/p\rfloor$. At a prime $r\in(K/2,K]$ only $D/r$ survives modulo $r$. For a product $Q$ of such primes and $gp\equiv W\bmod Q$, this gives $Q\mid h(h-g)$. If $1\le g\le H_0$ and $Q>\max(\lfloor g^2/4\rfloor,H_0(H_0-g))$, then $h=g$. For $K=11,p=5693$ this holds with $Q=77,g=13,H_0=14$. Enumeration gives just the nonempty mask omitting 4,10. This product argument was used in the earlier G24 and G25 calculations.

## Several possible serving sites

Use each distinct adjacent pair once, with weight $w_e\ge0$. Give each site one owner. For a whole admissible selection on a row, count the weights of distinct pairs served by its sites, once per pair on that row. Let $C_r$ be the maximum over that row. If sites outside the model can serve a pair, either include them as free options or remove the pair. Assign each covered pair to one of its selected ends. This proves the necessary inequality

$$
                   \sum_e w_e\le\sum_r C_r .
$$

A strict reverse inequality suffices. When several configurations generate the same start, merging it first is essential. If only a bound $\nu$ on the number of representations is known, $B$ surviving unit-weight representations give at least $B/\nu$ distinct pairs. Discard out-of-span, exceptional and unsupported representations before using this bound.

The seven-row [G8 control](contacts.py) has two alternatives per row. Each edge belongs to exactly two alternatives over all rows. Averaging within rows gives equality in total expected weight, hence the sum of row maxima passes for **every** nonnegative weighting. All 128 simultaneous choices miss an edge. Thus even an ideal weighted estimate can leave an integral conflict undetected.

## Why this leaves a gap

An argument at a specified maximum would need a lower estimate for actual distinct contacts and a compatible upper bound on what the same whole masks can serve. The two examples establish neither requirement uniformly. [Peng](https://hexagonmath.org/2612.00039v1) describes a reduction to a finite range. [Chen](https://aixiv.online/html/2612.03514v2) studies density. The paper and Lean results in [Endpoints](../Endpoints.md) use neither as an assumption.
