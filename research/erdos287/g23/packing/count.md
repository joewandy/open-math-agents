# Counting the signed contribution and switching the error term

Use the parameters and notation of (1). We prove the estimate on $X<p\le 2X$. Summing over geometric intervals gives (1), since the contribution through $\sqrt X$ is trivial and the main terms at fixed dyadic offsets have summable uniform bounds on the remaining range.

Put $L=\log X,\ \delta=4/68$. Use the reference count

```math
T=\frac{\mathfrak S(abh)}b\frac X{L^2}.
```

A potential pair has $ap+h=by$. Let $R(y)$ indicate that $y$ has no prime factor below $X^\delta$. The numbers $y$ lie between $aX/b+O(1)$ and $2aX/b+O(1)$. There are only $O_{a,b,h}(X^{1-\delta})$ integers in this range divisible by a square of a prime at least $X^\delta$, by summing over its possible roots. We can ignore these throughout the counting step as all the initial profile weights are bounded.

For each prime factor $r$ of a rough $y$, write $t_r=(\log r)/L$, with bin number $j=\lfloor68t_r\rfloor$. Use the coefficients $c_x$ of the table, divided by $10^6$, indexed by increasing tuples of bin numbers with repetitions allowed. Put $c_\varnothing=1$ and set unlisted nonempty coefficients to zero. Write

```math
A(y)=\sum_{S\subseteq\{r:r\mid y\}} c_{\mathrm{bins}(S)},
        \qquad E(y)=(-A(y))_+ .
```

Here and below the elements of $S$ are primes in different **positions**, which may have equal bins. Use distinct primes in the first sum, restoring all integers when expanding it by divisors. For large $X$, a prime $y$ has $R=A=1$. Hence

```math
1_{y\ {\rm prime}}\le R(y)A(y)+R(y)E(y).
```

## The direct sum

Sum the first term over the primes $p$ with $ap\equiv-h\bmod b$. Expand by a fixed marked profile $x$ and its squarefree product $d=\prod_{r\in S}r$. For a small squarefree sieve divisor $k$ supported below $X^\delta$, $kd\mid y$ asks for

```math
ap\equiv-h\pmod{bkd}.
```

Discard primes of $ah$ in the sieve. The prime $p$ is large, so none of those can divide $y$. Allow sieve primes dividing $b$, including the extra power that they introduce in $bkd$. The reference density conditional on the initial progression is $1/\phi(d)$ times the multiplicative density $g(k)$, where

```math
g(r)=\begin{cases}
 0&r\mid ah,\\
 1/r&r\mid b,\\
 1/(r-1)&r\nmid abh.
 \end{cases}
```

These are in $[0,1)$ because $abh$ is even. Mertens' product theorem gives

```math
\frac{1}{\phi(b)}V(X^\delta)
  =(1+o(1))\frac{\mathfrak S(abh)}b\frac{e^{-\gamma}}{\delta L},
 \quad V(z)=\prod_{r<z}(1-g(r)).
```

Indeed the ratio of $1-g(r)$ to $1-1/r$ equals the local factor of $\mathfrak S$ except at $r\mid b$, where the ratio is 1. The missing factors are exactly $b/\phi(b)$.

Use the admissible total level exponent $v$ of [the price computation](prices.md) at each marked vector $\mathbf t$, with $v=.6$ for the empty vector. The exponent for the remaining sieve tends from below to $v-\sum t_r$. The following bounds on the sum over $p$ after summation over $d$ include the limiting procedure in the distribution proof.

For a positive coefficient the upper sieve with parameter $s=(v-\sum t_r)/\delta$ supplies $F(s)$ times the indicated density with $k$ summed as $V(X^\delta)$. For a negative coefficient use the lower sieve with $f(s)$. When the lower price is zero, simply omit the term on that subcell. With $\mathcal L_c=F$ for $c>0$ and $f$ for $c<0$, we obtain

```math
\limsup_{X\to\infty}\frac{\sum_p R(y)A(y)}{T}
 \ \le\ \mu =
 \frac{1}{\delta e^\gamma}\sum_x
 \frac{c_x}{\prod_j m_j(x)!}
 \int_{\mathcal B(x)}
    \mathcal L_{c_x}\!\left(\frac{v-\sum_i t_i}{\delta}\right)
      \prod_i\frac{dt_i}{t_i}.
 \tag{2}
```

The sum uses all nonzero coefficients, including the constant term evaluated without integration. Here $m_j(x)$ is the multiplicity of bin $j$ in $x$, and $\mathcal B(x)$ is the product of the labeled intervals $[j/68,(j+1)/68)$, one per coordinate. On a cell with $v=0$ and negative coefficient the integrand is understood to be zero.

The prime number theorem gives $X/(\phi(b)L)$ as the unmarked prime count to leading order. Each marked variable ranges over primes with measure $1/(r-1)$. The sum of this weight over $X^\alpha\le r<X^\beta$ tends to $\log(\beta/\alpha)$. Contributions from equal primes in this product measure tend to zero. This proves the integral and the factorial factors in (2).

## The correction

Expand $R E$ by the **whole** profile $\lambda$ of $y$. Its value there is

```math
E_\lambda=\left(-\sum_x c_x\prod_j\binom{m_j(\lambda)}{m_j(x)}\right)_+.
```

For large $X$ there are at most 17 factors. The table has no marked bin reaching $1/3$, and each singleton coefficient is at least $-1$. For two factors at most one can be in a marked bin, so the correction vanishes for two or fewer factors.

Put $Y=aX/b$. The prime number theorem gives the correction sum over $Y+h/b<y\le2Y+h/b$, before testing $p$, as

```math
(\nu+o(1))\frac YL,\qquad
 \nu=\sum_{\lambda,\ r=|\lambda|\ge3}
 \frac{E_\lambda}{\prod_j m_j(\lambda)!}
 \int_{\mathcal B(\lambda),\ \sum t_i=1}
          \frac{dt_1\cdots dt_{r-1}}{t_1\cdots t_r}.             \tag{3}
```

Here $|\lambda|$ counts factors. First choose the first $r-1$ primes of product $w$, and use the prime number theorem for the last one near $Y/w$. The density in that last variable contributes $Y/(w L (1-\sum_{i<r} t_i))$ when its limiting exponent lies inside its specified bin. All exponents are bounded away from zero. In boundary strips the same expression up to a constant bounds the count, and the limiting product measure of the strips tends to zero with their width. Hence even profiles meeting a boundary only in a lower dimensional set do not add any main term. Restoring prime lists with repetitions at this point costs $o(Y/L^2)$ even without a sieve, since the number of orderings is bounded.

Now count products of primes $y$ which give $by\equiv h\bmod a$, with $(by-h)/a$ prime. Use a single upper sieve in the latter variable of level exponent tending to $3/5$ and endpoint exponent $1/4$. The switched distribution uses one prime in the smallest bin and all the other factors in the second variable. A choice of an occurrence in that bin can be fixed before computing the product count. The integer check also gives zero contribution at $r=3$ on every slice of positive measure. For $r\ge4$ the smallest bin has upper endpoint at most $1/4+1/68$ on such a slice. We can discard zero-measure profiles after bounding them by $o(Y/L^2)$. Indeed, when the sum of the lower or upper endpoints is one, every factor is within $O(1/L)$ in exponent of its respective endpoint, by the product condition. The number of ordered products is then $O(Y/L^r)$.

Here the sieve tests $by\equiv h\bmod ak$, so the same density calculation with $a,b$ interchanged applies. In the main term conditional on $y$ being coprime to the sieve modulus we may replace the number of such products by the unrestricted number. In absolute value the price of this replacement for any one product is bounded by a constant times

```math
\sum_{\substack{k\le X,\ (y,k)>1}}\frac1{\phi(k)}
      \ll (1+\log X)X^{-\delta}
```

since some prime of $y$ divides $k$, all are at least $X^\delta$, and $\sum_{k\le X}1/\phi(k)\ll1+\log X$ by expanding $k/\phi(k)$. All the sieve coefficients here are bounded. The reversed upper envelope has $s=(3/5)/(1/4)=12/5$, so $e^{-\gamma}F(s)/(1/4)=10/3$. Consequently

```math
\limsup_{X\to\infty}\frac{\sum_p R(y)E(y)}{T}
              \le (10/3)\nu,
```

using $Y/a=X/b$. This proves (1) by [the finite bounds](prices.md).
