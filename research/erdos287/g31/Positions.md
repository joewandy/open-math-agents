# Preserving the actual positions

This proves ingredients 1 and 3 of [Precision](Precision.md). Use its notation throughout. All sets of candidate positions are chosen before the target numerator. Write $R_0(d)=d/\varphi(d)$ in the following local estimate only. In the main proof $R_0$ denotes a mass.

## A contact bound that allows a large multiplier

Fix a positive integer $A$ and $h\le L^3$. Count primes $u\asymp V$ in an interval of length $O(V)$ for which

```math
Au\pm1=hP
```

with $P>N/L^3$ prime. For $N^{.02}\le V\le 2N$, the bound per sign is

```math
O\left(\frac{V R_0(A)R_0(h)}{h\log^2 V}
                     + V^{.8}(1+\log V)^2\right).                  \tag{9}
```

Constants may depend on the fixed comparison factors in $u\asymp V$. The multiplier may have prime factors much larger than the sieve level. This extra uniformity is needed twice.

Indeed $(A,h)=1$ is necessary. Write $u=u_0+hk$ in the one required residue class. The forms for $u,P$ in $k$ have determinant $1$ or $-1$. At each prime $r\mid Ah$ their product has one root modulo $r$, elsewhere two. If there are two roots at 2, there are no solutions for large $N$. Otherwise denote this count by $\nu(r)$.

For completeness take $z=V^{.4}$ and use multiplicative functions on squarefree integers given at primes by $g(r)=\nu(r)/r,\ f(r)=g(r)/(1-g(r))$. Write $G=\sum_{d\le z}^{\rm sf} f(d)$. Define coefficients by

```math
\sum_{\substack{k\mid d\\d\le z}}^{\rm sf} b_d g(d)
                         =\mu(k)f(k)/G
```

on this set. Inversion gives $b_1=1$ and

```math
|b_d|=\frac{f(d)}{g(d)G}
         \sum_{s\le z/d,(s,d)=1}^{\rm sf} f(s)\le1,
```

by including every product of such $s$ with a divisor of $d$ in $G$. Both primes exceed $z$. Square the sum of the $b_d$ over divisors of the product of the two forms. On the counted pairs the square is one. Summing over $k$ in the interval gives a main coefficient

```math
\sum_{d,e} b_d b_e g([d,e])
   =\sum_k^{\rm sf}\frac1{f(k)}
              \left(\sum_{k\mid d} b_d g(d)\right)^2=1/G ,
```

with the finite support understood, by expanding $1/g((d,e))$. Counting the residue classes gives total error at most
$(\sum_{d\le z}^{\rm sf}\nu(d))^2\le z^2(1+\log z)^2$, since $\nu(d)$ is bounded by the divisor count. This is the square in the G23 proof.

To bound $G$ below, first use local weights $2/r$. The sum of their products over squarefree indices through $z$ is $\gg\log^2 z$. Indeed group $\sum_{ij\le z}1/(ij)\gg\log^2 z$ by the radical of $ij$, the product of its different prime factors. Each group is bounded by the product of
$(1-1/r)^{-2}-1=2/r+O(1/r^2)$. On expanding, the nonnegative extra terms increase the sum by at most a bounded factor, since their sum over primes converges. At a prime dividing $Ah$ change $2/r$ to $1/r$. Writing the old sum as $U+(2/r)V'$, with $0\le V'\le U$ by separating out that prime, the loss factor is at most $(r+2)/(r+1)\le r/(r-1)$. Finally $f(r)$ is at least the resulting weight everywhere. This proves (9).

By expanding $R_0$ over squarefree divisors,

```math
\sum_{h\le y} R_0(h)/h
         \le (1+\log y)\prod_{r\ {\rm prime}}(1+1/(r(r-1))) .
```

Consequently when $A$ has a bounded number of distinct prime factors, the cost summed over both signs and $h\le L^3$ is $o(V/\log V)$ uniformly. For contacts between two large prime rows, at fixed $A,h\le L^3$ take $V=N/A$ and $Au\in I$ or one site away. Summing (9) over both coefficients and signs gives $O(N\ell^2/L^2)$. The total error is $O(N^{.8} L^8)$. No lower sieve or independence of neighbours enters.

## A fixed screen, including the ends

Put $M=\lfloor N/2\rfloor,\ Q=2\operatorname{lcm}(1,\dots,\lfloor\sqrt M\rfloor)$, as in the statement. Mark the following sites of $I$.

* All multiples of primes above $N/L^3$.
* All multiples of the first power **not dividing $Q$** for each base $p\in S$.

The second kind uses powers larger than $\sqrt M$ and costs $O(|S|\sqrt N)$ sites. The first kind costs $O(N\ell/L)$, by summing $\pi(N/h)$ over $h\le L^3$. Thus the marks and their neighbours occupy $o(N)$ positions. They include all the pins, and every reservoir row for any fixed $\eta>0$ eventually. A prime $p$ in the reservoir range exceeds $Y$ eventually, lies below $W$ and is excluded if in $S$. Its cofactor is at most $T/\eta<L^3$. Consequently none of its sites is pinned or marked by a power from $S$. The rows have no shared sites.

On each such row force a one at each endpoint and at every position next to a mark. The total forced count over these rows is $O(N\ell^2/L^2+|S|\sqrt N+1)$ by (9). Put

```math
Z_0=\exp(.0001\ell/\log\ell).
```

The total divided by $W/L$ is $O(1+\ell^3/H_\alpha(\ell))=o(Z_0)$. Thus only $o(W/L)$ rows lose more than $Z_0/200$ choices. The criterion uses positions, irrespective of whether the neighbouring site will actually be omitted.

The input from [G23](../g23/threshold/README.md#statement) for $x=N/p\le L^3$ gives the following conclusions for the reciprocals of the integer cofactors in $(\alpha x,x]$, after at most $\lfloor Z_0/100\rfloor$ deletions.

* Above $1.96T$ all residues occur except at most $N e^{-Z_0/5}$ exceptional primes.
* Above $(1+\gamma)T$ for each fixed $\gamma>0$, at most a fraction $e^{-2 Z_0}$ of residues is missing, with the same bound on the number of exceptional primes.

The estimate on exceptions is $o(W/L)$. Force an included left endpoint separately. Delete the forced positions from the window and translate residues by their actual sum. The deletion budget has room for rounding and endpoint choices.

Define $B_*$ by removing from the band $[aW,bW]$ the primes of $S$, rows with too many forced sites and the fixed **full** coverage exceptions. Here $x\ge T/b>1.96T$. This definition uses neither the bits nor $\eta$. For the remaining reservoir choose primes of $[\eta W,(1-\eta)W]$ outside $S$, with few enough forced sites and passing the near estimate at $\gamma=\eta/2$. Adjoin **all** of $B_*$ irrespective of those near exceptions. By the prime number theorem (5) follows, since the discarded primes cost $o(W)$ in total log. The mass of these rows is $O_\eta(1/L)$ by counting $O(W/L)$ rows of length at most $T/\eta$ above $.15N$. This proves ingredient 1.

## Build the fixed part at the right mass

Set aside the **entire** rows at $\mathcal P$, the bulk and the terminal reserve of [Grid](Grid.md). All their choices will be made later. Respect all pins on $F$. Elsewhere outside the set-aside sites select every odd site, both endpoints, all marked sites and their neighbours. The bulk and terminal sites are even, unmarked and away from marks. Every remaining unassigned site is even with both neighbours selected. The same holds for every site of the bulk and terminal reserve. At a possible omission in a prime row, neither neighbour is marked and both are selected by the neighbour rule. A pinned omission may touch another pinned omission. No other missing edge is necessary.

Let $h$ be the bulk mass. By [Grid](Grid.md), its limit belongs to $(0,.008)$, and the terminal mass is $o(1)$. With the set-aside sites uncounted, the current mass is at most $\tfrac12\log(1/.15)+o(1)<.949$ by alternating the harmonic interval and charging the $o(N)$ extra sites. Including all remaining free evens gives at least $\log(1/.35)-h-o(1)>1.041$. Thus add free evens until reaching $t-h/2$, with overshoot at most $7/N$. This fixes real mass to within enough slack to perform the following arithmetic operations. It need not be a cover while the set-aside bits are absent.

## Lower digits at the tested primes

We adapt G13, §1. Let $s$ denote the current provisional mass. At each $p\in S$ use (1) at $q_p=p^{d_p}$. All selected terms in that row are already counted, as none was set aside. Every other term after multiplication by $q_p$ has valuation at least one. Thus $v_p(s)\ge 1-d_p$.

At each $p$ process powers $q=p^d\le Y$ with $d>v_p(Q)$, in descending order. At entry $v_p(qs)\ge0$. We only need to hit a residue at $p$, then descend one digit. Write $K=N/q$, so $N^{.02}\le K\le 2\sqrt N$. Candidate centres are $qj$ with

```math
j=c r,\quad c=1\ (p=2),\quad c=2\ (p\ne2),\qquad
         .48K<cr\le.50K,\qquad r\notin S\text{ prime}.
```

These are even marked sites in the interior, unpinned, initially selected, and have exact valuation $d$ at $p$. The only other possible factor in $S$ is one copy of 2 when $p$ is odd. It is absorbed by $Q$. Thus distinct required levels never use the same site. Changing such terms cannot disrupt another base's already attained valuation relative to $Q$.

Discard centres touching any other mark. Estimate (9) with $A=cq,\ V=K$ excludes $o(K/\log K)$ for the ordinary prime marks. For a power $q'$ from the second kind, each sign in $cqr\pm1\equiv0\bmod q'$ excludes at most $O(1+K/\sqrt M)$ integers $r$. A common factor of $cq$ and $q'$ makes the contact impossible. Including exclusion of $S$ itself costs $O(|S|(1+K/\sqrt M))=o(K/\log K)$. The prime number theorem leaves at least $.005K/\log K$ centres for large $N$.

For $0<h'<p$ and $y=10^{-4}/L$, a small phase $\|h' j^{-1}/p\|\le y$ gives

```math
jz=h'+ap,\qquad |z|\le yp,\qquad |a+h'/p|\le yK.
```

For each of at most $2yK+1$ integers $a$ the nonzero value $h'+ap$ has absolute value at most $N$ for a solution and at most $L/\log(.24K)$ possible prime factors $r$. Hence fewer than $.001K/\log K$ phases are small. The independent fair subset law on these centres has each nontrivial coefficient bounded by
$\exp(-\Omega(K/(\log K\,L^2)))=o(1/N)$, using $|\cos\pi z|\le e^{-2\|z\|^2}$. Fourier inversion gives every residue. Delete the subset with sum of $j^{-1}$ equal to the **current** residue of $qs$. This makes $v_p(s)\ge1-d$, including the carry from any earlier deletions.

At the end write $R_0=s$. There were at most $O(|S|L)$ levels, each costing at most $2\sqrt N$ sites. Thus $R_0=t-h/2+o(1)$. Every possible denominator divisible by a prime in $\mathcal P$ was set aside, so (6) and the coprimality assertion hold. Each new omission is even with both neighbours permanently selected. The row guards and the set-aside even sites therefore preserve exactly $U_\pi$, regardless of the choices still to be made. This proves ingredient 3.
