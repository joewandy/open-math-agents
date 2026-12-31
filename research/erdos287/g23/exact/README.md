# A dichotomy for the original denominator gap problem

Write $L=\log N,\ \ell=\log L$ and use natural logarithms. For every integer $N\ge3$ with $\log\ell\ge300$, set

```math
I=[\lfloor 97N/300\rfloor,N]\cap\mathbb N,\qquad
     B=2\cdot10^{35} L\ell\log\ell.
```

At least one of the following two statements holds.

* **Consecutive integers with large prime powers.** There is a pair $n,n+1\in I$, each divisible by a prime power exceeding $N/B$. More explicitly,

```math
n=p^i c,\qquad n+1=r^j d,\qquad p^i,r^j>N/B ,
```

  where $p,r$ are different primes and $i,j,c,d$ are positive integers with $c,d<B$.
* **Many actual counterexamples.** At least $2^{\lfloor N/100\rfloor}$ different subsets of $I$ have reciprocal sum exactly one and meet every adjacent pair in $I$. Sorting any of them gives a strictly increasing sequence of at least two integers above one, with every gap at most two and largest term $N-1$ or $N$.

DirectChoice.either proves the alternative for sets. DirectMass and Sequence287 connect the exact sets to the sorted sequence. In DirectLimit, `near_log` assumes the original conjecture and concludes that the pair must exist. Conversely, `absence` turns absence of such a pair into a counterexample at this scale.

The two outcomes may overlap. The first is **necessary** if the conjecture is true, and the exponents there may exceed one. These results give no proof that the pair appears at every maximum or that such a pair suffices to force a gap. They furnish no actual counterexample. The coverage criterion concerns a single set with an exact sum and gives no solution of Sloan's independent-choice condition.

## More precise location, and what happens when a short pair is present

Let

```math
a=\log\lceil220L\rceil,\quad b=\log a,\quad 1\le u\le b,\quad
 A=10^{12}u L\lceil 10^{23}u^2 a b\rceil,\qquad
 m=\lfloor(1/3-.01/u)N\rfloor.
```

The interval is now $[m,N]$. The threshold for powers is $N/A$. Taking $u=1$ gives the statement above by unit_bound. Taking $u=b$ gives $m=N/3-o(N)$ with $A=O(L\ell(\log\ell)^4)$.

Here is the precise version for deciding whether a choice on the short levels extends. Write $T=\lfloor N^{.99}\rfloor$, $Q=\operatorname{lcm}(1,\ldots,T)$,

```math
E_p=3\left\lfloor\frac{\max(0,\lfloor\log_p N\rfloor-15)}{3}\right\rfloor,\qquad
  D=\operatorname{lcm}\left(Q,\prod_{p\le N}p^{E_p}\right)
```

with the product over primes. This choice of grid simplifies the final adjustment in the earlier paper argument. The earlier multiplier is a different specialization of the same all-level extension theorem.

A positive power $d=p^j\le N$ is active when it does not divide $D$. Its length is $K=N/d$. A site in the interval is short if it is a multiple of an active power with $K<A$. Let $H$ be the set of short sites.

The short prescription specifies omissions $Z\subseteq H$, with $F=H\setminus Z$. It is compatible if $F$ meets every adjacent pair within $H$ and

```math
\operatorname{lcm}\left(D,\operatorname{lcm}(1,\ldots,\lfloor N/A\rfloor)\right)
       \sum_{n\in F}1/n\ \in\mathbb Z .
```

The full alternative for **each** compatible prescription is as follows.

1. At least $2^{\lfloor N/100\rfloor}$ exact sets meet every adjacent pair, agree with $F$ on $H$, and include every odd site outside $Z$.
2. Some active $d$ with $K\ge A$ gives more than

```math
t(K)=\frac{K}{10^{122}\ell u^{10} b^4}
```

   disjoint pairs of consecutive short sites. Their witnessing prime bases are all distinct. At least one endpoint in each pair is selected. Each witnessing power also divides an omission from $Z$ at distance one from a multiple of this **same** $d$. Also $|F|>t(A)$ and $|Z|>2t(A)$.

In particular if there is no short pair then $Z=H$ is compatible and the first outcome follows. When a short pair exists there might be **no compatible prescription**. In that case the conditional statement gives no multiplicity of obstructions.

## How the construction preserves a single set

* All-level descent uses at most 17 active exponents per prime and the one-level inverse and geometry argument. It gives the obstruction or one set on the $1/D$ grid respecting the prescription. The retained set contains all divisors of $D$ in the interval.
* Even cubes allow successive corrections in blocks of three exponents. Each new deletion lies next to permanent divisors. The resulting set $S$ still meets every adjacent pair, contains every divisor of $Q$ in the interval and retains the prescribed bits and every other odd site. Its reciprocal sum is on the $1/Q$ grid.
* Divisor counting gives $1.04\le R(S)\le1.15$, where $R(S)=\sum_{n\in S}1/n$. At least $0.29N$ even sites divide $Q$ together with their two neighbors in the interval. Independently the reserve supplies at most $N/1000$ even divisors of $Q$ whose odd neighbors avoid all short levels. DirectSafe shows that both neighbors of each reserve site lie in this very $S$.
* Write $w$ for the reciprocal mass of the reserve. Use greedy deletions at safe even sites outside the reserve to reduce $R(S)-1$ to the interval $[w/2,w/2+4/N]$. All deletions stay on the same grid. The common label argument and finite Fourier inversion let us delete a subset of the reserve with mass equal to the remaining surplus. Every removed site is even with both odd neighbors retained. The reciprocal sum is now exactly one.
* The same correction accepts arbitrary choices on any $\lfloor N/100\rfloor$ of the safe sites outside the reserve. The cost of imposing those deletions is at most $0.01/0.32$, while the guaranteed surplus is at least $0.04$. This is why the conclusion is exponential in $N$.
