# An exact reserve for the least common multiple through the square root

Use $L=\log N\ge4800$ and $Q=\operatorname{lcm}(1,\ldots,\lfloor\sqrt N\rfloor)$. We construct a set

```math
C\subset(.5N,.83N],\quad n\mid Q\ (n\in C),\quad N^{.88}\le |C|\le N^{.905}.
```

Let $w=\sum_{n\in C}1/n$, so $N^{-.12}\le w\le2N^{-.095}<1$.
Every real $x\in[w/3,2w/3]$ with $Qx\in\mathbb Z$ is a subset sum of these reciprocals. This is a small version of [the earlier grid argument](../../notes/effective.md), available because a limited number of neighboring pairs may be missed.

## Construction

Take $H=64L$. For each highest power $q=p^{v_p(Q)}$ at a prime $p\le\sqrt N$, put

```math
Z_q=\sqrt{.5N/(qH)}.
```

Choose $\lceil N^{.4}\rceil$ distinct blocks indexed by $d=q u v$, where $u<v$ are primes other than $p$ in $(Z_q,1.05 Z_q]$. All these choices exist. Indeed $N^{.247}< Z_q<1.05Z_q<\sqrt N$ since $\log(2H)<.006 L$. The [Chebyshev function estimate](rows.md#dimensions) gives more than $.04 Z_q/L>N^{.24}$ eligible primes after removing $p$.

In each block take the sites $dt$ for **every** prime $t\ne p$ in $(H,1.5H]$. They divide $Q$ since $u,v,t,p$ are distinct primes at most $\sqrt N$ and $q\mid Q$. They lie strictly above $.5N$ and at most $.5\cdot1.05^2\cdot1.5 N<.83N$. The product of the primes common to any two blocks exceeds $N$. Indeed the difference in $\vartheta$ exceeds $.39H$, and the removal of at most two primes costs at most $2\log(1.5H)$.

Take $C$ to be the union. The upper bound follows from $3HN^{.9}\le N^{.905}$. There are at least $\sqrt N/L$ distinct $q$'s by the estimate at $\sqrt N$. Each site is counted at most $L^2$ times since $p$ and $t$ are prime divisors, each with at most $L$ choices (a product of $s$ distinct primes is at least $2\cdot3^{s-1}$). Fixing $p,t$ recovers $q,d$. This proves the lower bound since $N^{.9}/L^3\ge N^{.88}$.

## Fourier argument

Choose sites independently with probability $\rho=x/w$. Fourier inversion modulo one on the $Q$-grid gives the probability of obtaining $x$ modulo one as

```math
Q^{-1}\sum_{-Q/2<z\le Q/2,\ z\in\mathbb Z}
   \operatorname{Re}\prod_{n\in C} f(z/n),
   \qquad f(t)=\mathbb E e^{2\pi i(\xi-\rho)t},\qquad
     \xi\sim{\rm Bernoulli}(\rho).
```

Since $w<1$, obtaining $x$ modulo one gives equality. Here
$|f(t)|^2=1-4\rho(1-\rho)\sin^2(\pi t)$
implies $|f(t)|\le \exp(-\|t\|^2)$ with distance to the nearest integer.

The zero term contributes one. All products with $|z|\le N^{.6}$ have nonnegative real part. Each factor has real part at least $1/2$ and imaginary part of magnitude at most $50|z/n|^3$ by the cubic Taylor remainder and centering. Thus the sum of absolute arguments is at most $800N^{-.2}<1$. For $N^{.6}<|z|\le .18N$, we have $N^{-.4}<|z|/n<.36$. The total cost here is at most $N\exp(-N^{.08})<.01$.

Finally suppose $|z|>.18N$ and put $V_0=N/(4H)$. A site is bad when no multiple lies in $(z-V_0/2,z+V_0/2)$. Call $q$ good when some block at $q$ has no bad site. All sites of this block then have the same multiple in this interval since $d>V_0$. For any two such blocks these integers coincide because both are divisible by a common product of primes exceeding $N$. So there is an integer in the interval divisible by $D$, the product of the good $q$'s. If there are none take $D=1$ and the integer $z$. At least one power fails since $z$ is centered modulo $Q$ and far from zero.

If $s\ge1$ powers fail there are at least $sN^{.4}/L^2$ bad sites by the multiplicity bound. Each has $\|z/n\|\ge1/(8H)$. The product therefore has modulus at most

```math
\exp(-sN^{.4}/(64L^2H^2))\le N^{-10s}.
```

For fixed failing powers there are at most $(V_0+1)Q/D\le2N^{1+s}$ choices of the residue $z$ modulo $Q$, by choosing the displacement and the common multiple modulo $Q$. There are at most $N^s$ choices of failing powers. The total cost over all $s\ge1$ is less than $.01$. Positivity follows, proving the reserve assertion.
