# How well can one list imitate an exact unit sum?

**Paper theorem, G31.** There is a sharp trade between the number of prime conditions one imposes and how close a single ordered list can come to a target from both sides. It applies even with the choices already fixed on every very short prime row. The conclusion concerns genuinely different masses. Attaining the target itself is a separate and much stricter condition.

The quantitative input about prime rows is the [G23 moving-window estimate](../g23/threshold/README.md). The joint construction below uses no occurrence estimate for neighbouring primes. It works for sufficiently large integers with no numerical onset given here.

## Precisely which lists?

Let $N,m$ be integers with $.15N\le m\le .35N$. Select a subset of $I=[m,N]\cap\mathbb Z$ containing both ends. Write $x_n$ for its bits, $R(x)=\sum_{n\in I}x_n/n$ and $U(x)=\{n\in[m,N-1]:x_n=x_{n+1}=0\}$. A gap of length $d$ costs $(d-2)_+$ missed pairs. With endpoints present, $U(x)=\varnothing$ is exactly the required absence of gaps of length three or more.

Take natural logs and set

```math
\alpha=m/N,\qquad L=\log N,\qquad \ell=\log L,\qquad
 c_\alpha(y)=\log\#\left\{\sum_{j\in A}1/j:A\subseteq(\alpha y,y]\cap\mathbb Z\right\},
```

```math
H_\alpha(v)=\int_1^v c_\alpha(y)y^{-2}\,dy,\qquad
 T=L\ell/H_\alpha(\ell),\qquad W=N/T,\qquad Y=N^{.98}.
```

Here $1\ll H_\alpha(\ell)\le(\log 2)\log\ell$, by the single term 1 near the lower limit and the number of bits. Thus $T=L^{1+o(1)}$, $W>Y$ eventually. The formula for $T$ uses the actual window, even when an endpoint is integral.

Fix constants $0<a<b<1/1.96$ and $0<\delta<1$. Choose **any** set $S$ of at most $N^{.01}$ primes through $N$. For each $p\in S$ take its first power $q_p>Y$, even if that exceeds $N$. Prescribe the bits at all sites of $I$ that are

* divisible by an ordinary prime larger than $W$, or
* divisible by one of the $q_p$.

Write $F$ for this set and $\pi$ for its prescribed bits. Require consistency on overlaps and a one at either endpoint that occurs. For each $p\in S$ require

```math
v_p\left(\sum_{q_p j\in F,\ \pi(q_p j)=1}1/j\right)\ge1.       \tag{1}
```

Use $v_p(0)=+\infty$. Keep the entire rational sum in (1), since $p$ can divide $j$. Write $U_\pi$ for all adjacent pairs with two prescribed zeros. To require gaps at most two, take $U_\pi=\varnothing$. We also allow arbitrary $U_\pi$ and require **no other miss**. This version gives a nonempty subject of study even where the unrestricted gap conclusion is already known.

There is a set $B_*$ containing all but $o(W/L)$ primes of $[aW,bW]$, disjoint from $S$, chosen using $N,m,S,a,b$ **before any bits are prescribed**. Take any $B\subseteq B_*$, a positive integer $D$ supported on $S\cup B$, and any residue $u\bmod D$. Require $R$ to be integral at all $p\in S\cup B$, meaning its reduced denominator is prime to these primes. Also require $R\equiv u\bmod D$, evaluated by inverting this reduced denominator. Define

```math
J=\log D+\sum_{p\in B}\log p\le(1-\delta)W.          \tag{2}
```

The small set $S$ is arbitrary. The large set $B$ is chosen from a screened band. Those permissions are different. The logarithmic price for integrality on $S$ alone is absorbed by the error term, even if a prime needs many powers.

## Result

Let $\mathcal V$ consist of the **distinct rational masses** of lists with these endpoint, pin and arithmetic requirements and $U(x)=U_\pi$. For $t\in[.99,1.01]$ set

```math
d_\pm(t)=\min\{\pm(v-t):v\in\mathcal V,\ \pm(v-t)>0\}.
```

Then both sets of strictly positive errors are nonempty and

```math
\boxed{\log\max(d_-(t),d_+(t))=-W+J+o(W).}                 \tag{3}
```

This is uniform in the displayed data for fixed $a,b,\delta$. The larger error is measured because one side could lie extraordinarily close to the target. A value exactly equal to $t$ does not enter either minimum. Without the digit conditions one can take $S=B=\varnothing,\ D=1$.

Conditions (1) are necessary in every list integral at $S$. In fact, multiply $R$ by $q_p$. Every contribution outside this row has valuation at least one and the product $q_p R$ also has valuation at least one. In the stated regime (1) and the elementary pin checks suffice for (3). No initial solution is assumed.

## Why the exponent cannot be larger

Let $C_*=\prod_{p\le W}p^{\lfloor L/\log p\rfloor}$, the product over primes. The prime number theorem and the bound $O(\sqrt N L)$ for the log cost of higher powers give $\log C_*=W+o(W)$. If two lists have the same prescribed bits, any difference is supported on sites dividing $C_*$. Therefore $C_* (R_2-R_1)$ is an integer. At every prime in $B$ it is divisible by that prime as well as the prescribed digit power, since the two masses are locally integral, agree to the requested digits and the prime divides $C_*$. The factors of $D$ supported on $S$ also divide this integer. For different masses it follows that

```math
|R_2-R_1|\ge D\prod_{p\in B}p/C_* .                  \tag{4}
```

The slash divides the whole numerator by $C_*$. In particular the sum of the two opposite errors is at least this large, proving the lower bound in (3). This argument does not require a gap hypothesis.

## Three ingredients for the return

Here are the ingredients used below, with proofs in [Positions](Positions.md) and [Grid](Grid.md). Choose any fixed sufficiently small $\eta>0$ with $\eta<a,\ 1-\eta>b$.

1. Keep a set $\mathcal P$ of primes in $[\eta W,(1-\eta)W]$, disjoint from $S$ and containing $B_*$. Put $P=\prod_{p\in\mathcal P}p$. Then

```math
\log P=(1-2\eta+o(1))W .                    \tag{5}
```

   The **whole** row at $p$ has sites $pj\in I$. Its endpoints and sites needing protection must be selected. Subject to those ones the possible values of $\sum 1/j\bmod p$ miss a fraction $o(1)$, uniformly. For $p\in B_*$ they miss nothing. The total mass of all these rows is $O_\eta(1/L)$.
2. Put $M=\lfloor N/2\rfloor,\ Q=2\operatorname{lcm}(1,\ldots,\lfloor\sqrt M\rfloor)$. There is a set of even divisors of $Q$ in $I$, disjoint from those prime rows and the pins, whose mass contains every point of the $1/Q$ grid in $[.4h,.6h]$ as a subset sum. Here $h$ is the mass of its bulk component, with a fixed positive limit below .008. Its selected subset may be chosen last.
3. Apart from these two collections one can fix a single selection of mass

```math
R_0=t-h/2+o(1),\qquad v_p(Q R_0)\ge0\quad(p\in S).
                                                                       \tag{6}
```

   Its denominator is coprime to $P$. For **every** choice allowed in 1 and 2, the combined selection respects the original pins, both endpoints and precisely the permitted misses. In (6) even a forced one in a row of $\mathcal P$ is counted later as part of that row. There is no double charge.

## One numerator, then one list

Fix $0<\epsilon<\delta$ and take $\eta<\epsilon/4$ as well. Set $Z=QP$ and search for

```math
R=R_0+n/Z,\qquad n\in\mathbb Z .
```

The exact local conditions for $p\in S\cup B$ become

```math
n\equiv Z(u-R_0)\pmod {p^{v_p(Z)+v_p(D)}} .                  \tag{7}
```

The right side is locally integral by (6) and coprimality for $B$. This statement includes $v_p(D)=0$, when only integrality is required. By the Chinese remainder theorem it specifies one progression of step

```math
d=D Q_S\prod_{p\in B}p,\qquad Q_S=\prod_{p\in S}p^{v_p(Q)}.
```

Its log is $J+o(W)$ since $\log Q_S=O(|S|L)$. For every remaining $p\in\mathcal P\setminus B$ the step is a unit. In the numerator, permit exactly the residues

```math
n\equiv (Z/p)\sum_{pj\ \mathrm{chosen}} j^{-1}\pmod p       \tag{8}
```

for a whole mask from 1. The coefficient is invertible and $j\mid Q$ since $j\le T/\eta$. At members of $B$ every class in (7) is already allowed.

Each open interval of real masses of width $\exp(-W+J+\epsilon W)$ immediately below or above $t$ contains

```math
\exp((\epsilon-2\eta+o(1))W)
```

candidates from (7). Indeed multiply by $Z$, divide by $d$ and allow an endpoint error of two. The following elementary version of [G30's sieve](../g30/Lift.md#a-sieve-on-the-target-numerator) gives an $n$ satisfying (8) simultaneously on each side.

For clarity, let $n_0\ge e^{cW}$ be the number of consecutive progression terms under consideration, $c>0$ fixed. At $s=O_\eta(W/\log W)$ primes avoid a proportion $\rho_p=o(1)$, uniformly. Put $v=\sum\rho_p=o(W/\log W)$. Truncate inclusion-exclusion at odd order $j\sim cW/(4\log W)$, using the full sum if $j\ge s$. For each subset of $i\le j$ primes the count satisfying all the forbidden conditions is $n_0\prod\rho_p$ over that subset with error at most $W^i$, by counting the relevant residue classes. Hence total rounding costs at most $2^s W^j\le e^{cW/2}$. The product $\prod(1-\rho_p)\ge e^{-2v}$ eventually. The omitted absolute tail divided by $n_0$ is at most $\sum_{i>j}v^i/i!=o(e^{-2v})$, by $v=o(j)$ and the factorial bound. The odd truncation is a lower bound, so a term survives. This is a counting argument about the same progression index. Separate lists of acceptable numerators would not be sufficient.

Choose the actual masks in (8) for that one $n$, including the protected sites. Their total mass $r$ has $Zr$ integral. All other rows contribute zero modulo each $p$ to that cleared mass. Thus $P\mid n-Zr$ and $n/Z-r$ is on the $1/Q$ grid. By (6), $r=o(1)$ and $\epsilon<\delta$, this remainder is $h/2+o(1)$. Select its exact representation from 2. The disjoint union with the masks and the selection of 3 has mass exactly $R_0+n/Z$, in the required **open** interval. This proves the upper bound on both errors for every fixed $\epsilon>0$ sufficiently small. The definition of $B_*$ is independent of this choice. Combining with (4) proves (3).

The arithmetic reasoning gives each displayed error on an actual list. It gives no way to prescribe the integer $n$ associated to the exact target. See [Consequences](Consequences.md) for the case of full very-short-row integrality, a separate bound for each side at one, and the status of the gap problem.
