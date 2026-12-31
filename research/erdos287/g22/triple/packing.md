# Splitting the primes of a sieve divisor

Here we prove the length conditions of [the Type II estimate](distribution.md#splitting-the-weight-for-type-ii) using real logarithms. The six initial positions and the stopping rule adapt [Pascadi, Proposition 5.2 and Lemma 5.3](https://arxiv.org/pdf/2505.00653v2#page=24). Packing.lean verifies this argument for arbitrary lengths of the tail, given the prefix and order hypotheses stated there.

Write $p_i=\log_x P_i$ for the logarithms of the ordered dyadic upper endpoints of a box meeting the Rosser support. Allow equal endpoints and pad to six places with zeros at the end if necessary. The sequence is nonincreasing and nonnegative. At odd $j$

```math
p_1+\cdots+p_{j-1}+3p_j\le .565991 < .5661 .
```

Indeed the cutoff is $X^{.56599}\le x^{.56599}$, and the change to upper endpoints costs at most $(10^{18}+2)\log_x2<.000001$. At every $j$ the same bound holds with $2p_j$ in place of $3p_j$. At even positions use the previous odd position. This also bounds the sum of the whole list, so padding is legitimate.

We use the following rule repeatedly. Two bins with nonnegative remaining capacities of sum $B$ can accommodate an ordered list $t_1,\ldots,t_l$ whenever $\sum_{i<j}t_i+2t_j\le B$ at every step. Indeed one bin must have room for $t_j$, since the remaining capacities sum to at least $2t_j$. The order in this rule is the order for checking the inequalities.

## Three bins when $.08\le\nu\le.3145$

Use capacities

```math
s_*=\nu-.000001,\quad d_*=.2516,\quad f_*=.3774-s_*,
 \qquad g_*=.5661-s_* .
```

Here $g_*$ is a shared upper bound for the sum in the last two bins. Their individual capacities sum to $g_*+.0629$.

First ignore the shared bound and plan the first six placements. Write $a,b,c,d,e,f$ for the first six logarithms in decreasing order. The following tests come from the bounds on $3a,\ a+b+3c,\ a+b+c+d+3e$ and the order.

* If $a+d+e\le .2516$, set these three aside in the middle bin. The other two bins have total capacity .3774. Apply the two-bin rule to $b,c,f$. In detail $2b\le.3774,\ b+2c\le .3774,\ b+c+2f\le.3774$. For the middle test use $2b+3c\le.5661$ and $c\le.5661/5$. For the last test use $3(b+c+2f)/2\le a+b+c+d+3e$.
* If $b+c+e\le.2516$, set those aside. The two-bin rule applies to $a,d,f$. Here $2a\le.3774$ and $a+2d\le(.5661+a)/2\le.3774$. If $3d\le a$, then $a+d+2f\le2a$. Otherwise $3(a+d+2f)/2\le a+3d+3f\le a+b+c+d+3e$.
* Otherwise $b+c\le.2516$, since $b\le.1887$ and $2b+3c\le.5661$. Set $b,c$ aside. Adding the two failed tests gives $a+b+c+d+2e>.5032$, so $e<.0629$. Also $a+d+2e<.3145$ by subtracting $b+c+e>.2516$ from the fifth odd bound. Thus $a+d+f+2e<.3774$ and we can use $a,d,f,e$ in that order.

The real linear implications in all three cases are checked in `six`.

Now execute the plan in the **original order**, watching all four remaining capacities $s,d,f,g$. If $g\le d$ or $g\le f$, switch immediately to the two-bin rule with capacities $s,g$, using the larger of the last two bins for $g$. The hypothesis follows from the all-position bound with coefficient two. Until this switch, $g$ is larger than each of $d,f$, so every planned step fits its shared bound too. After the sixth step, if still following the plan, each of $d,f$ exceeds .0629 by $d+f=g+.0629$. Every subsequent item is at most .0629 by the seventh odd bound and monotonicity. Place it in the middle bin and check again. This proves that the plan can be completed regardless of the tail.

Put the short Selberg divisor of exponent at most .000004 in the last bin. With $s,d,f$ now the exponents used, we have $s\le\nu-.000001,\ d\le.2516,\ f\le.3774-s_*+.000004,\ d+f\le.5661-s_*+.000004$. These imply (1) in the distribution estimate by substitution, as in `margins`.

## Two bins when $.3145\le\nu\le1/3$

Reserve .000004 for the short divisor in the first bin and apply the two-bin rule with capacities $\nu-.000005,\ .566-\nu+.000001$. Their sum .565996 exceeds .565991. Equivalently we may append .000004 to the list of prime slots, since $.565991+.000008<.566$, and apply `long` to the extended list. The two bins then have exponents at most $\nu-.000001,\ .566-\nu+.000001$ including the short factor. This also proves the length conditions. The same rule with total capacity .566 supplies the Type I split in the distribution estimate.
