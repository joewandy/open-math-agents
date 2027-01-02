# Approximating the roughness test and computing the two moments

These two sections are from the earlier argument. The [reserved progression proof](../reserve/Removal.md) supplies the arithmetic averages using the ordinary character large sieve. Use that proof for the omitted prime. [Rule](Rule.md) defines the score and its residual.

## 1. Obtaining a polynomial for the low part

Let $Y=X^\eta$ for $\eta=10^{-8}$, and let $B$ be the following block sieve on $Z<p\le Y$, omitting the reserved prime when present. For $j\ge0$ let $s_j(t)$ count the distinct prime divisors in that range with $\eta/2^{j+1}<\log_X p\le\eta/2^j$. Put
$$
 B(t)=\prod_{j\ge0}\sum_{r=0}^{4096+2j}(-1)^r\binom{s_j(t)}{r}.
$$
Only finitely many factors differ from one. Its divisor support has exponent at most $8196\eta=.00008196$. Put $L_i=B(T_i)D(T_i)$, with $D$ from Rule. Use different letters for this polynomial and the fixed slope denominator in the G41 construction. Let $F_i,R_i$ be the scores in Rule. In the norm $\|f\|^2=\langle f^2\rangle$ we have
$$
 \|L_i\|^2\le e^{810}d,\quad
 \|F_i-R_i-L_i\|^2\le e^{-8500}d . \tag{3}
$$

Here is the truncation check. With $r$ distinct hits above $Y$ through $X^{.474}$, $|D|\le4^r$, by $|1-\sum_{p\in A}g(x_p)|\le 2^{|A|}$ and the subset sum. The smallest $\lfloor3r/4\rfloor$ hits give
$$
 16^r\le256\sum_{a\mid T_i,\ a\le X^{.76}}41^{\omega(a)}
$$
where $a$ uses just distinct primes of this range. Its complete-cycle expectation before the factor 256 is at most $\exp(41\cdot19)$ by the reciprocal prime bound, since $\log(.474/\eta)<18$. Use the [sharper block calculation](basis/Composites.md) with this range. The geometric correction at an offending block is at most $4\cdot10^{-4096-2j}$ since $e\cdot144/4096<.1$. The probability of no small hits is bounded by $2/(\rho \eta V)$, where $\rho=\varphi(W)/W$. The extra allowance from the conditional short weight in Complete is below 1.00001. All moduli in this bound use at most exponent $.025+.76+4(.00008196)<.79$. Counting in the actual interval changes it by less than $X^{-.20}$ after normalization using the coefficient and scale estimates of [Products](basis/prior/Products.md). Thus the multipliers of $d$ are below $256\cdot 3e^{779}/\eta$ for the norm and this same bound times $\sum_j4\cdot10^{-4096-2j}$ for the squared discrepancy. These give (3), including slack for repeated primes. Indeed $(B-\mathbf1_{\rm no\ small})^2\le B^4-\mathbf1_{\rm no\ small}$. A square of a prime above $Y$ divides the tested value at most $2N_0/(Y-1)+X^{.51}$ times in total by the simple congruence count. On the no-small event the error from such repeats is bounded using $r\le10^8+1$, $B=1$ and the pointwise subpower bound for $P^2$ in [Interval](basis/Interval.md). No bound for $B$ at exceptional small hits is needed in that repeat argument.

## 2. The two integrals

Use $s=.012$, $w=.450$, $L=.474$. At total log size exactly 1, the score is $g(x)$ for two factors with smaller size $x$. For three ordered sizes $x\le y\le z$, $x+y+z=1$, its value is
$$
 U(x,y,z)=\frac{\max(0,\min(x-s,1-2L+s,1-L-z))}{w}.
$$
Indeed when $z<L-s$ all three are in the linear region. When only $z$ is saturated, use $x+y=1-z$. If $y$ is also saturated, the score is $g(x)$. The given formula also vanishes in the excluded region $z\ge1-L$.

Define, for $r=1,2$,
$$
 M_r=1+\int_s^{1/2}\frac{g(x)^r}{x(1-x)}dx
     +\int_{\substack{x\le y\le z,\ x\ge s,\ x+y+z=1\\z\le1-L}}
        \frac{U(x,y,z)^r}{xyz}\,dx\,dy .
$$
The initial 1 is the prime term. There is no ordering factorial on these ordered regions. [cert.py](cert.py) proves $M_1<2.4903$ and $M_2<1.8746$. Its [integer quadrature data](cert.log) are in units of $10^{-7}$. [Removal, section 6](../reserve/Removal.md) gives an independent integration using rational arithmetic.
