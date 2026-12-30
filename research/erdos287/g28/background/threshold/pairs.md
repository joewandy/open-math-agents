# Reusing a pair of denominators in two independent sums

Let $W(y)=(\alpha y,y]\cap\mathbb N,\ 0\le\alpha\le .37$. For a set of denominators $U$ use $V(U)$ for its set of distinct rational reciprocal subset sums, including zero. Write $c(y)=\log|V(W(y))|$. This calculation is uniform in $\alpha$.

## The elementary gain

If both $j,2j$ are present, their four possible sums are

$$
          \{0,1,2,3\}/(2j) = \{0,1\}/(2j)+\{0,1,2\}/(2j).
$$

Independently choosing a digit on each side is legal. Decode the total digit in binary to obtain an ordinary subset with no repeated integer. The two sides have six joint choices for four rational values. A uniform choice of digits weights the middle values twice as often as the ends.

We will use many disjoint such pairs. Call their bases $j$ independent when their reciprocal subset sums are all different over the rationals. Let $m$ be the number of independent pairs used. Place all single digits from the pairs in a set of sums $U_1$. Put all three-way digits and the remaining unpaired sites in $U_2$. Then

$$
    V(W(y))=U_1+U_2,\qquad
    \log |U_1|+\log|U_2|\ge c(y)+m\log(3/2).                       \tag{1}
$$

This includes collisions among the three-way digits and the unpaired sites.

Indeed $|U_1|=2^m$. For any finite rational set $Y$ and $v>0$,

$$
   |Y+\{0,v,2v,3v\}|\le\tfrac43 |Y+\{0,v,2v\}|.
$$

Partition by cosets of $v\mathbb Z$ and order each coset. If its successive gaps in units of $v$ are $g_i$, the two sizes on this coset are $4+\sum_i\min(g_i,4)$ and $3+\sum_i\min(g_i,3)$. Enlarge the three-way digits one after another to get (1). In particular no independence from the rest of the window is needed.

## How many pairs we can use

**Lemma.** For every real $y\ge10^6$ there are at least $.051c(y)$ independent bases in $(\beta y,y/2]$, where $\beta=.34$ if $\alpha\le .34$, and $\beta=.37$ otherwise. They give disjoint pairs because $2\beta>1/2$.

We use the prime estimates

$$
 \frac s{\log s}\le \pi(s)\le \frac s{\log s}
      \min(1.26,1+1.5/\log s),\qquad
 |\vartheta(s)-s|\le s/(2\log s)
 \quad(s\ge563)
$$

from [Rosser and Schoenfeld, (3.2), (3.5), (3.6) and Theorem 4](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=6). Write $k=\log y,\ w=\min(\log k,\log 10^6),\ a=ye^{-w}$.

Separate all primes $q>y/k$ through $y$. Each has an associated row $qW(y/q)$. The rows are disjoint as $y/k>\sqrt y$. The remaining sites use only primes up to $y/k$. Their common denominator has logarithm at most $1.26y/k+\sqrt y\,k$, counting the first powers by $\pi(y/k)$ and all further powers at bases through $\sqrt y$. The mass through $y$ is at most $1+k$. Hence the log number of remaining sums is at most $1.46y/k$, since $k^2/\sqrt y+k\log(2+k)/y<.20$ at $10^6$ and the terms decrease.

Recurse on rows with $y/q\ge10^6$. The terminal rows have $a<q\le y$. Let $\alpha_0=0$ in the first case for $\beta$, and $\alpha_0=.34$ in the second. Use $c(y/q)\le ((1-\alpha_0)y/q+1)\log 2$. By partial summation

$$
 k\sum_{a<q\le y}1/q
 \le 1.5/k+w(1+1.5/(k-w))k/(k-w)=R.
$$

Here and below the sums over $q$ are over primes. The lower boundary subtracts at least $k/(k-w)\ge1$. The total cost at this node, excluding recursive children, is at most $Cy/k$, where

$$
 C=1.46+.694(1+1.5/k+(1-\alpha_0)R).                                \tag{2}
$$

Costs are upper bounds, so the sum over all nodes bounds $c(y)$ without assuming equalities between any log counts.

At each terminal row take the bases $qj$ with

$$
     1\le j\le J,\qquad \beta y/j<q\le y/(2j),\qquad
     J=\min(J_*,\lfloor\beta e^w\rfloor),\quad J_*=
       \begin{cases}40&\beta=.34,\\64&\beta=.37.\end{cases}
$$

The lower endpoint ensures $q>a$. By the estimates for $\vartheta$, we obtain at least $D y/k$ bases, with

$$
 D=\left(\tfrac12-\beta-\frac{.5+\beta}{2(k-w)}\right)
            \sum_{j=1}^J\frac1j .                                     \tag{3}
$$

The same $q$ can contribute several bases.

### Two exact checks

* For fixed $q$ put $i=\min(J,\lfloor y/(2q)\rfloor)$. The possible $j$ belong to $(2\beta i,i]$. Each of these rows through $J_*$ has distinct reciprocal subset sums. To check this, in a signed relation with coefficients $0,\pm1$, remove any term whose deletion changes the common multiple. The top prime power that is lost forces that term's coefficient to vanish by clearing and reducing modulo its prime. A lone term also vanishes. The [certificate](pairs.py) checks all 40 and 64 initial rows and every removal.
* We have $D>.051 C$ for all $k\ge\log(10^6)$. The same certificate uses lower endpoints $13.81,15,18,24,30,40,60,100,300,1000$. On each interval it substitutes the lower endpoint for $k$ and rounds the upper bound for $w$ up to the next hundredth in (2) and (3). For $J$ use the lower endpoint of $k$ in place of $e^w$, valid also on the last unbounded interval. The ratios $k/(k-w)$ decrease in $k$ for fixed $w$. The last interval uses $w\le13.82$. Logs are bounded by the series for $2\operatorname{atanh}z$ with $z\le1/3$. The smallest certified lower bound for $10^6D/C$ is 51302.

### Joining the independent sets

At every node use only the bases from rows, including those returned by the recursive children. In a signed relation clear by the product of the row primes times $D_0=\operatorname{lcm}(1,\ldots,\lfloor k/2\rfloor)$. All selected inner indices are at most $k/2$. Reduce modulo a row prime $q$. Its inner signed sum times $D_0$ must be divisible by $q$, but has absolute value at most

$$
       4^{k/2}(1+\log k)<y/k<q .
$$

For the [elementary common multiple estimate](../alternate/README.md#why-we-can-use-the-same-prime-several-times) we only need $D_0\le4^{k/2}$. The strict inequality holds at $k=13.81$ and improves since $(1-\log 2)k-\log k-\log(1+\log k)$ increases. Each inner relation therefore vanishes. Induction and the terminal checks give independence. The count follows by summing (2) and (3) over all internal nodes.
