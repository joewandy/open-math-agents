# The first correction comes from the order of the compulsory omissions

This is a paper refinement of [the endpoint estimate](Optimal.md). It distinguishes a missed pair from a consecutive pair of selections. Either can change the parity of a pattern which is otherwise alternating. The trade is different near the two ends of the interval.

Continue with $L=\log N,\ \ell=\log L,\ c=\mathrm e^{-2}$, an attainable maximum $N$, the latest possible **seed** minimum $\Phi$, and $G(N)$ the fewest missed adjacent pairs in an exact list ending at $N$. Form the compulsory omissions

$$
 Z=\{j p\le N:p>1.47N/L\ {\rm prime},\ j\ge1\}.
$$

Use $L\ge4800$ for the explicit inequalities. By [the row argument](Optimal.md#3-two-estimates-uniform-in-the-maximum), $N\notin Z$.

## A formula without any unknown exact list

Order $Z\cap[cN,N]$ and keep the intervals between successive members $x<y$ of **odd** difference. For each such interval choose a sign $\sigma_x\in\{1,-1\}$, requiring $-1$ if $y=x+1$. Write $w_i=cN/i$, and

$$
 P(N)=\min_\sigma\left\{\#\{x:\sigma_x=-1\}
              +\left(cN-\Phi+\sum_x\sigma_x w_x\right)_+\right\}.
$$

There is only a one-dimensional minimization after finding $\Phi$ and the ordered prime multiples. Given the number of extra negatives, place them at the earliest free intervals. Exchanging a later negative with an earlier positive cannot increase the objective because the weights decrease.

**Result.** Uniformly as $N$ tends to infinity through attainable maxima,

$$
                    G(N)=P(N)+O(N\log\ell/L).                       \tag{1}
$$

There are $O(N\ell/L)$ members of $Z$ by summing $\pi(N/j)$ over $j\le L/1.47$. Thus this implies the leading term in [Optimal](Optimal.md). For fixed $\delta>0$ and $\Phi\le(c-\delta)N$, the positive part in the definition of $P$ is eventually always active. Then

$$
  P(N)=cN-\Phi+
        \sum_{y=x+1}(1-w_x)+
        \sum_{y>x+1}\min(w_x,1-w_x) ,                               \tag{2}
$$

where both sums are over the stated odd intervals. In particular this applies to **all** the qualifying pairs in [Endpoints](Endpoints.md), since $\Phi\le3N/23<cN$.

The sum of the two corrections in (2) has order **exactly** $N\ell/L$, using the [G23 ten-layer bound](background/alternate/README.md#reusing-an-omission-at-another-multiple). That estimate also gives the effective lower bound

$$
               G(N)> cN-\Phi+10^{-6}c N\ell/L
                   \quad(\Phi\le cN,\ L\ge4800).                    \tag{3}
$$

The proof of (1) does not need the ten-layer bound. The latter is an additional paper input for the positive size and (3).

## Lower bound for any one list

Use $m=\min S$. Write $b_j\in\{0,1\}$ for the membership indicators. Let $U,V$ be the starting positions of 00 and 11 respectively in $[m,N]$. Then $g=|U|$ and

$$
  2R(S)=\sum_{i=m}^N1/i+\sum_{i\in V}1/i-\sum_{i\in U}1/i+
      b_m/m-\sum_{j=m+1}^N b_j/(j(j-1)).                             \tag{4}
$$

Indeed sum $b_i+b_{i+1}=1+1_{i\in V}-1_{i\in U}$ with weight $1/i$ and use $b_N=1$. For a list the last two terms have sum at least $1/N$.

Restrict $U,V$ to starts at least $cN$, calling the new sets $U',V'$, with $u=|U'|$. Drop the other positive terms. Removing $g-u$ harmonic terms costs at most the sum of the first $g-u$ reciprocals. Thus

$$
 2\ \ge\ \log\frac{N+1}{m+g-u}
       +\sum_{i\in V'}1/i-\sum_{i\in U'}1/i .
$$

Exponentiate, use $\exp v\ge1+v$, and also keep the literal number of late misses. This gives

$$
       g\ge u,\qquad
       g\ge cN-m+\sum_{i\in V'}w_i+\sum_{i\in U'}(1-w_i).            \tag{5}
$$

Every summand on the right after $cN-m$ is nonnegative.

For every counted interval $[x,y]$ with $x\ge m$ the two end bits are zero. Alternation alone cannot give both zeros at odd distance. Choose one equal edge in $[x,y)$. Its sign is positive for 11 and negative for 00. These starts are distinct. A positive one contributes at least $w_y$ to (5), a negative one at least $1-w_x$. The loss in using $w_x$ in place of $w_y$ for positives sums to at most one by telescoping. The first inequality in (5) counts at least the chosen negatives. Using $m\le\Phi$ and taking the larger bound proves $g\ge P-1$ if $m\le cN$. The estimate (3) follows directly *before* telescoping. The G23 bound supplies more than $10^{-6}N\ell/L$ odd intervals in $(.37N,.99N]$. Each contributes at least $c$ under either sign.

For $m>cN$ use the following elementary strip estimate. In any interval of width $O(N\ell/L)$ in $[.12N,N]$ the set $Z$ has $O(N\ell^2/L^2)$ members. At fixed $j$ subtract the theta estimates at both ends divided by $j$ and divide by the minimum log prime. This costs $O(N\ell/(j L^2)+1)$. Sum over $j\le L/1.47$. If $\Phi-cN\le |Z|$, the intervals beginning before $m$ cost $O(N\ell^2/L^2)$ in the objective even after assigning their signs arbitrarily subject to the adjacency rule. Otherwise the positive part vanishes for all signs. Only forced adjacent negatives then count. Those at or beyond $m$ are actual misses. For earlier ones use the uniform [G23 two-form contact bound](background/defect/contacts.md#application), $O(N\ell^2/L^2)$, for the containing set $Y$ on $[.13N,N]$. This proves the lower side of (1). Equivalently one can ignore the adjacency restriction throughout the lower bound and put it back at this same total cost.

## Constructing an almost optimal exact list

Choose minimizing signs. Write $s=\sum_x \sigma_x w_x$, $\eta=\log\ell/L$, and

$$
                   a=\lceil cN\exp(s/(cN)+\eta)\rceil.
$$

Then $a=cN+s+O(N\eta)$, and also $a-cN=O(N\ell/L)$. In particular $a>.13N$ for sufficiently large $N$. On $[a,N]$ make every site of $Z$ zero. Alternate between consecutive such sites at even distance. At odd distance insert exactly one equal edge. For a negative sign use 00 starting at the left end. For a positive sign use 11 at the last two interior sites. The latter is possible because the distance is then at least three. Use the same signs as above for unchanged intervals. Give any new odd intervals a legal sign. Extend by alternation in the two outer fragments and impose $b_N=1$. When there are no zeros in the prescribed set simply alternate and include $N$.

The strip estimate changes $O(1+N\ell^2/L^2)$ choices. The total change from using the location of each positive edge in place of the left endpoint is bounded by telescoping, with weights now bounded by $cN/a$ on the new interval. The right boundary costs at most one extra equal edge. Thus this word has at most $\#\{\sigma_x=-1\}+O(N\ell^2/L^2)$ misses inside the tail. Equation (4) applies also if $b_a=0$, with terminal error $O(1/N)$. It gives

$$
         2R=\log(N/a)+s/(cN)+O(\ell^2/L^2)
            =2-\eta+O(\ell^2/L^2).
$$

Take a seed $F$ attaining $\Phi$. Override its whole row, and keep its sites below $a$ too. In the case $N\mid Q$ just keep $N$. Omit all sites on other rows in $X,Y$ as in [Optimal, §1](Optimal.md#1-an-endpoint-test-with-an-attainable-bound). These changes agree with all the zeros in $Z$, since the grid seed cannot contain any such site. The number of changed sites is bounded by

$$
    O(\sqrt N+L^2N^{.75})+|(Y\setminus Z)\cap[a,N]|=O(N\eta).
$$

For the last term use (4) of [Optimal](Optimal.md#3-two-estimates-uniform-in-the-maximum) and $1/n\ge1/N$. In particular omitting **all** short ordinary rows initially would have given too large a cost without first respecting $Z$.

Include $C,J$ as in the tail proof. The only upward changes in mass cost at most $(1+L)/\sqrt N+w+.02/(L\ell^2)=o(\eta)$, so the first mass is below one. The final fill has ample mass since $\log(N/a)\to2$. Correct each row and cross exactly as before. Filling can only help edges inside the tail. The actual final deletions affect at most $2(|C|+|J|)=o(N\eta)$ pairs, since $|J|<.01N/(L\ell^2)$ by [the rectangular count](d/Return.md#2-two-reserves-that-avoid-the-pins). The part before $a$ costs at most $(a-\Phi)_+$ further pairs, including the edge crossing to the tail. In all

$$
     G(N)\le\#\{\sigma_x=-1\}+(cN-\Phi+s)_+ + O(N\eta).
$$

This proves (1).

The spacing and span restrictions of [Endpoints](Endpoints.md) have separate formal proofs. This argument uses the analytic inputs and exact correction of [Return](d/Return.md), the G23 contact upper bound for the boundary case in (5), and for (3) the G23 count of odd intervals. It neither evaluates the prime correlations in (2) nor turns a small asymptotic error into zero missed pairs.
