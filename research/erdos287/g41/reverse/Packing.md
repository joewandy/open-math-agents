# Reversed correction with two copies

**Input for the price.** Use $b=.569860,\ A=.8998,\ u=(1+A-2b)/3=.253360$.
For every $w\in[.033,.225020]$ and every decreasing nonnegative upper Rosser
list at level $b$, there is a $W\in[w,w+\eta]$, $\eta=.024990$,
with a placement satisfying

```math
s\le W,\qquad r\le b-W,\qquad d\le u,\qquad f\le A-2W .
```

Each slot goes into the shared product $s$ or into $r$. Each slot in $r$
has two copies, one per column. Each copy goes into $d$ or $f$, so
$d+f=2r$. The choice may depend on the whole list. This is a support
calculation for [the two columns](../assign/Moving.md). It assumes the stated
freedom in $W$ and does not establish the distribution estimate.

## Completing a prefix

For each odd position, the slot $p$ and sum $t$ of earlier slots obey
$3p+t\le b$. At every position
$2p+t\le b$, by order and the preceding odd test at even positions.
Write $X=W-s,\ G=b-W-r,\ Y=u-d,\ Z=A-2W-f$ for the remainders.
Then $X+G=b-t,\ Y+Z=2G+\tau$ with $\tau=u+A-2b=.013440$.
Suppose a prefix fits for at least one allowed $W$, and every further
slot is at most $T=\tau+2\eta=.063420$.

If some feasible $W$ has $Y$ or $Z$ at most $\tau$, fix it.
The other copy bin can take $2G$. Use the ordinary two-bin rule on
$X,G$. If instead $X\le\tau$ at some feasible $W$, fix it and use
$X$ whenever possible. For $p>X$, $G\ge2p-X>p$ and
$Y+Z\ge4p-2X+\tau\ge3p$. This suffices for two copies, since either
both bins take one or the larger takes two. The bound on $X$ persists.

Otherwise both endpoints $w,w+\eta$ are feasible. Indeed a truncated
interval would have a feasible boundary with $X,G$ or $Z$ zero, and
$G=0$ implies $Y,Z\le\tau$. If $p\le X(w+\eta)$, put it in the
shared product. Else $X(w)<p-\eta$, giving $G(w)>p+\eta$ and
$Y+Z>2p+2\eta+\tau\ge3p$ there. Put both copies in the available bins.
In either case retain all feasible $W$ for that choice and repeat.

## Continuous interval replay

Slot seven is at most $b/9\le T$. Pad the first six with zeros if
necessary. [The replay](verify.py) starts them in $[0,b]^6$, in
millionths. Propagate lower bounds by order. At zero-based odd-test
positions $i=0,2,4$ round up the bounds

```math
p_i\le (b-\textstyle\sum_{k<j}l_k)/(3+i-j),\qquad 0\le j\le i ,
```

using lower endpoints $l_k$ and order. Propagate upper bounds by order.
Discard boxes contradicting these tests. Use only the initial sequence of
upper endpoints exceeding $T$. For each shared subset, form every
attainable sum $d\le u$ by adding each unshared item twice as optional
copies. The largest such sum minimizes $f$. Put $H=\min(b-r,(A-f)/2)$.
If $s\le H$, the interval of $w$ certified is exactly
$[s-\eta,H]$ for that subset on the upper endpoints. The same placements
work on actual slots by monotonicity. If the union fails to cover the
required interval, bisect a widest relevant slot and keep both closed
children. A failure at width one stops the replay.

Run `bash g41/verify.sh` from the collection root.

[Result](verified.txt) at .569860 was 2,971 nodes, 36 empty leaves and
1,450 certified leaves. An initial .568 run passed. At .569868 the first
box approach stalled at unit width near $(.189948,.094981,.094981,.094981)$.
The upper endpoints need not jointly satisfy the prefix tests.

## Analytic check at the boundary

There is also a short proof for both .569860 and .569868. Scale the
slots and totals $s,r,d,f$ by dividing by $c=b/9$. Use one-based
positions and put $e=\eta/c,\ v=(w+\eta)/c$.
Then $v\le4,\ e<1/2,\ u/c\ge4,\ A/c\ge15-2e$, so the completion
threshold is at least 1. Use the prefix of slots $p_i>1$ (at most six).
Greedily put a slot in $s$ if it fits capacity $v$, otherwise in $r$.
Choose $W/c=\max(s,v-e)$. With $r=0$ this works immediately.

Let $j$ be the last unshared slot, and $t_i$ the sum through slot $i$.
Then $r+v<t_{j-1}+2p_j\le9$ by the failed placement.
The whole prefix has $s+r<8$ by the doubled last-slot test. Hence
it suffices to select copies with $2\le d\le4,\ 2(r+v)-d\le15$,
since $2(s+r+e)-d\le15$ as well. Send every other copy to $f$.

* For odd $j$, $r+v<9-p_j<8$. For $j=2$,
  $2(r+v)-p_2<2p_1+3p_2\le15$.
  In either case take $p_j$ once if at least 2, twice otherwise.
* For $j=4$ with slot two unshared, take $d=p_2+p_4\le4$ by
  $2p_2+3p_4\le9$. Then
  $2(r+v)-d<2p_1+p_2+2p_3+3p_4\le9+p_1+2p_3\le15$,
  since $p_1+4p_3\le9$.
* For $j=4$ with slot two shared take $d=2p_4\le18/5$.
  If $p_3\ge1.5$, then $r+v-p_4<t_4\le9-p_3\le7.5$.
  Otherwise slot one unshared gives $v<p_1$, hence
  $r+v-p_4<2p_1+p_3\le7.5$. Slot one shared gives
  $r+v-p_4\le v+p_3<7.5$.
* For $j=6$ some slot $k$ from two through five is unshared since
  their sum exceeds 4. Take $d=p_k+2p_6>3$. It is at most 4
  by $2p_2+5p_6\le9$.

The second value is the ceiling for this uniform placement test. For two
equal slots $b/3$ near this level, at most one copy fits in $d$.
With neither slot shared one needs $w\le(A-b)/2$. Sharing one needs
$w\ge b/3-\eta$. These endpoints separate inside the required interval
when $b>3(A+2\eta)/5=.569868$ near the ceiling. Strictly decreasing
slots just below $b/3$ preserve any open separation. This obstruction
concerns these capacities alone.
