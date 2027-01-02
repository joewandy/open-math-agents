# Separating the largest prime

This is an exact calculation on the integers for the [new score](Rule.md). It works before averaging. It gives a shorter divisor sum and distinguishes the signs when there are exactly four factors. The dependence on the cofactor stays in the expression.

## An identity for all remaining inputs

Suppose $t$ is eligible with $h\ge4$ prime factors, $t=bp$ with largest prime $p$. Write $x=\log_X p$, $\xi=\log_X t\in[1,1.000001]$, $x_d=\log_X d$, $G(d)=\sum_{q\mid d,\ q\ {\rm prime}} g(x_q)$, $H=1-G$ and $\delta=\xi-x-L$. Here $L=.474$, $s=.012$, $w=.450$. Use the Möbius function $\mu$. Then
$$
 R(t)=\mu(b)\sum_{\substack{d\mid b\\x_d<\delta}}\mu(d)H(b/d)
       +\sum_{\substack{d\mid b\\x_d\le L-x}}\mu(d)H(pd). \tag{1}
$$
To see this, split $D$ according to whether the chosen divisor contains $p$. For the terms omitting $p$ the unrestricted alternating sum over $b$ vanishes, since $H$ is affine and $b$ has at least two prime factors. Replace these terms by the negative of their complement, and write each complementary divisor as $b/d$. The terms containing $p$ pick up a minus sign from $\mu(p)$. Use $R=-D$ on these inputs, including when $D$ is zero. Strictness of the first cutoff is important.

The first sum only needs $x_d<.526001-1/h$ and the second $x_d\le.474-1/h$, since $x\ge1/h$. If $x\ge L-s=.462$ the second sum vanishes term by term, since $g(x)=1$ and every allowed $d$ has $G(d)=0$. If $\delta\le0$ both sums vanish. For exactly four factors the two bounds are **.276001 and .224**. With four factors on each side the product of the two auxiliary divisors has exponent below .552002. This last observation does not give a modulus estimate for the pair, because the choice of $p$, the factorization of $b$ and the signs are constrained too.

## Four factors

Write $a\le b'\le c\le x$ for the four log sizes. To avoid confusion, $b'$ is a single size while $b=t/p$ is an integer. We obtain
$$
 -\frac{2}{75}\le R(t)\le\frac{199}{225},\qquad
 R(t)<0\ \Longrightarrow\ x>\xi-.486\ge.514. \tag{2}
$$
For $x\ge .462$ and $\delta>0$ there is a sharper bound $w|R(t)|\le|\delta-s|$.

**First case, $x<.462$.** No triple has size at most $L$. If $a\le s$, adjoining or removing this smallest factor cancels all terms. Indeed every singleton among the others can be adjoined to it, and every pair among the others has size at least $\xi-a-x>L$. Otherwise all four scores are linear. Direct expansion gives
$$
 wR=3L-2s-\xi-\sum_{\{i,j\}}(L-x_i-x_j)_+,
$$
where the sum is over the six unordered pairs. This is at most $.398$. No two disjoint pairs are short since $2L<\xi$. In order of increasing number of short pairs the possible values are

| Pairs of size at most $L$ | $wR$ |
|---|---:|
| None | $3L-2s-\xi$ |
| Only $(a,b')$ | $2L-2s-c-x$ |
| Those from $a$ to $b',c$ | $L-2s+a-x$ |
| Those from $a$ to all other factors | $2(a-s)$ |
| All pairs within $a,b',c$ | $\xi-2x-2s$ |

Each is nonnegative by $a>s$ and $x<L-s$. The upper bound $.398/.450=199/225$ is attained in the size model by four equal parts.

**Second case, $x\ge .462$ and $\delta>0$.** Use (1). At most two sizes among $a,b',c$ can be strictly below $\delta$, since $\delta\le .064001$ and they sum to $L+\delta$.

* If exactly one is below $\delta$, then $R=g(a)$.
* If two are below and their sum is below $\delta$, the affine alternating sum is zero. If two are below but their sum is at least $\delta$, then $R=1-g(c)$.
* If none is below $\delta$, then $R=g(a)+g(b')+g(c)-1$.

For $\delta\ge s$ these cases give the single expression
$$
 wR=\max(0,\min(\delta-s,a-s,L-s-c)).
$$
For example when no size is below $\delta$, $c\le L-\delta$ so all three scores are linear. When exactly one size is below, $c\le L-a$. With two below, $c>L-a$.

For $0<\delta<s$ the first two cases give zero, since $a<s$ or $c>L-\delta>L-s$ as appropriate. In the last case the sum of the three scores is at most one. If $c\ge L-s$ the other two sizes are at most $s$ by $a+b'\le s+\delta$ and $a,b'\ge\delta$. If $c<L-s$ there is no upper clipping. With at least two positive scores, subtract at least $2s$ and either the third size or $s$, in total at least $2s+\delta$, from $L+\delta$. The sum is then at most $(L-2s)/w=1$. Its lower bound is $1-(s-\delta)/w$ by the linear formula when there is no upper clipping, and by saturation otherwise. This proves (2).

[split.py](split.py) compares (1) with the defining sum and checks the four-factor formulas using exact arithmetic. See [the output](split.log). No claim is made about how often any row of the table occurs.

## Use in the remaining problem

For two such numbers write $t_i=b_i p_i$ and $t_j=b_j p_j$. Keep the equation
$$
 c_i b_i p_i-c_j b_j p_j=h_i-h_j
$$
and the signed coefficient $A_{g_j-g_i}$ in the sum. A focused next test is whether the four-factor formulas allow an estimate in this equation over the actual weighted interval, beginning with the part where $x_i,x_j\ge .462$ and only the first sums in (1) survive. No region has been discarded from [the required inequality](Rule.md). The cases with five or more factors also remain.
