# How the two prime rows restrict each other

[Two distant rows](README.md) · [Proof](Proof.md) · [Scale](Scale.md) · [Exact example](Control.md)

## Data and hypotheses

Use an integer cap $K$ on the number of positive multiples of each
prime through the maximum $M$. Let $D>0$ be a common multiple of
$1,\ldots,K$, and set
$$
 C=\sum_{i=1}^K D/i,\qquad
 G=\prod_{\ell\in T}\ell,
$$
where $T$ is a set of primes in $(K/2,K]$. The two row primes
$p,q$ exceed both $G$ and $K$. Take
$$
 H\ge\max(\lfloor C/p\rfloor,\lfloor C/q\rfloor),\qquad
 M<(K+1)p,\quad M<(K+1)q .
$$
A row is occupied if at least one of its multiples is selected. A
cofactor is the index of that multiple. An unavailable cofactor is
treated as absent. The two rows can be very far apart.

For a finite set $S\subseteq[1,M]$ of distinct integers with
reciprocal sum one, put $I=\{i:pi\in S\}$, $J=\{j:qj\in S\}$.
The [projection](../lean/Sites.lean) from the exact identity, via the earlier
[row divisibility lemma](../lean/Exclusion.lean), gives
$$
  \sum_{i\in I}D/i=p a,\qquad
  \sum_{j\in J}D/j=q b .
$$
For occupied rows $1\le a,b\le H$. In particular the actual
contributions to the unit sum are $a/D,b/D$. The reasoning below
would also apply to two independently legal nonempty rows.

## A signed relation

Write $C_T=\sum_{\ell\in T}D/\ell$. Modulo any $\ell\in T$
only index $\ell$ can contribute. The [G24 prime-cofactor
lemma](../lean/Rigidity.lean) gives
$$
          G\mid a(pa-C_T),\qquad G\mid b(qb-C_T).
$$
For any integers $u,v$ with $G\mid pu-qv$, subtract multiples of
these expressions to obtain
$$
 \begin{aligned}
 p a b(av-bu)
   &=a(pa-C_T)bv-b(qb-C_T)av-(pu-qv)ab^2 .
 \end{aligned}
$$
Since $p>G$ is prime, $G\mid ab(av-bu)$. If
$H^3(|u|+|v|)<G$ then the absolute value is strictly below $G$.
Both $a,b$ are positive. Hence
$$
                         av=bu.
$$
[Agreement.lean](../lean/Agreement.lean) proves the exact identity and bound.
It keeps both unknown factors of the divisible expression until the
size comparison has been made.

Three consequences follow.

* For $u>0>v$ there is a contradiction, regardless of either
  cofactor pattern. Equivalently a small **positive sum** of the
  two primes divisible by $G$ rules out simultaneous occupancy.
* For $u,v>0$ and a prime $K/2<r\le K$ with
  $r\nmid D/r$ and $r\nmid uv$, the two sites $pr,qr$
  have identical membership. Indeed $pr$ occurs exactly when
  $r\nmid a$, and $qr$ exactly when $r\nmid b$, by reduction
  modulo $r$. The prime $r$ need not be in $T$.
* When $G\mid p-q$ the sharper bound $H^3<G$ suffices
  to force $a=b$, because $|a-b|\le H$.
  If $M=qK$, $K$ is prime, $K\nmid D/K$, and $p>q$,
  occupancy of $p$ would require $pK$ to be present. This is
  beyond $M$. [Sites.lean](../lean/Sites.lean) proves these implications
  from the reciprocal identity. No assumption about the gaps is needed.

## When a relation is guaranteed

Fix $R\ge1$ with
$$
                 G<(R+1)^2,\qquad 2RH^3<G.
$$
When $G>4H^6$, $R=\lfloor\sqrt G\rfloor$ works.
There are $(R+1)^2$ pairs of indices $0\le i,j\le R$ and
only $G$ residues of $pi+qj$. A collision gives signed coefficients
$u,v$, not both zero, with $|u|,|v|\le R$ and $G\mid pu-qv$.
This uses no information about which sites are selected.

If $M=qK$ as above, $qK$ is selected and $pK$ is unavailable.
The isolated bit at $K$ forces $K\mid a$ and $K\nmid b$.
Consequently **every** such relation must satisfy
$$
                         uv>0,\qquad K\mid |u|.
$$
[Relation.lean](../lean/Relation.lean) checks both the existence and the
universal implication. The [expanded import](../lean/Reimport.lean) checks
the hypotheses independently of the definitions of a legal row.

The [exact control](Control.md) passes these necessary tests. It
also explains why imposing more variants of the same test cannot find a
new contradiction after both fully specified rows are already legal.
All the identities in this section follow from their two separate
divisibilities, the cap and the two membership requirements. An
inconsistency elsewhere needs information from outside those two rows
or from further coverage conditions.

## What happens below the top half

Let $r$ be a prime with $r\le K<3r$.
Only the two indices $r,2r$ can contribute modulo $r$.
For a nonempty legal row at $q$, the positive quotient $b$
is unique when $H^3<G$. Apply the equal-value argument to two
selections at that same prime. An available nonempty reference
selection fixes the value. If its total modulo $r$ is neither
$D/r$ nor $D/r+D/(2r)$ modulo $r$, no selection can
contain $r$. In the absence of the second index the first
alternative alone suffices. An empty row also omits $r$.
[Hole.lean](../lean/Hole.lean) verifies the criterion.

This last argument controls individual positions, even where the row
itself may be occupied. To force a gap one still has to locate an
incompatible neighbour somewhere that a candidate must cover.
